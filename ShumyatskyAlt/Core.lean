module

public import Mathlib

/-!
# Core infrastructure for Shumyatsky (2015) Theorem 3.1

Defines `HasCoprimeCommRep s g` (representing `g = ⁅a, y⁆` with `sign a = s`, `a ^ 4 = 1`,
and `Odd (orderOf y)`), proves closure under conjugation, disjoint sums, and sign-flipping
via a disjoint swap of two 2-cycles of `a` fixed by `y`, proves the bridge to
`alternatingGroup (Fin n)`, and verifies all small finite base blocks.
-/

open scoped commutatorElement
open Equiv Equiv.Perm

@[expose] public section

namespace ShumyatskyAlt

/-- Standard `n`-cycle on `Fin n`: sends `i ↦ i + 1 (mod n)`. For `n = 0` or `n = 1` it is `1`. -/
def stdCycle (n : ℕ) : Perm (Fin n) where
  toFun i := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
  invFun i := if h : i.val = 0 then ⟨n - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val + 1 < n
    · simp [h]
    · simp only [h, ↓reduceDIte]; omega
  right_inv i := by
    ext
    by_cases h : i.val = 0
    · have hlt : ¬ (n - 1 + 1 < n) := by omega
      simp [h, hlt]
    · have hlt : i.val - 1 + 1 < n := by omega
      simp [h, hlt]
      omega

/-- `HasCoprimeCommRep s g` means `g = ⁅a, y⁆` where `sign a = s`, `a ^ 4 = 1`, and
`orderOf y` is odd (which automatically implies `sign y = 1` and `Coprime (orderOf a) (orderOf y)`). -/
def HasCoprimeCommRep {α : Type*} [Fintype α] [DecidableEq α] (s : ℤˣ) (g : Perm α) : Prop :=
  ∃ a y : Perm α, g = ⁅a, y⁆ ∧ Perm.sign a = s ∧ a ^ 4 = 1 ∧ Odd (orderOf y)

lemma sign_eq_one_of_odd_order {α : Type*} [Fintype α] [DecidableEq α]
    {y : Perm α} (hy : Odd (orderOf y)) : Perm.sign y = 1 := by
  have h1 : (Perm.sign y) ^ (orderOf y) = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Perm.sign y) with h | h
  · exact h
  · rw [h, Odd.neg_one_pow hy] at h1
    exact absurd h1 (by decide)

lemma coprime_order_of_pow_four_eq_one_of_odd {G : Type*} [Group G]
    {a y : G} (ha : a ^ 4 = 1) (hy : Odd (orderOf y)) :
    Nat.Coprime (orderOf a) (orderOf y) := by
  have hdvd : orderOf a ∣ 4 := orderOf_dvd_of_pow_eq_one ha
  have h4 : Nat.Coprime 4 (orderOf y) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hy.not_two_dvd_nat).pow_left 2
  exact h4.coprime_dvd_left hdvd

/-- Bridge from `HasCoprimeCommRep 1 g.1` to the exact `Kourovka.«18.117»` alternating-group goal. -/
theorem exists_coprime_comm_of_rep {n : ℕ} (g : alternatingGroup (Fin n))
    (h : HasCoprimeCommRep 1 g.1) :
    ∃ x y : alternatingGroup (Fin n), g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  rcases h with ⟨a, y, hg, ha_sgn, ha4, hy_odd⟩
  have hy_sgn : Perm.sign y = 1 := sign_eq_one_of_odd_order hy_odd
  let x' : alternatingGroup (Fin n) := ⟨a, ha_sgn⟩
  let y' : alternatingGroup (Fin n) := ⟨y, hy_sgn⟩
  refine ⟨x', y', ?_, ?_⟩
  · apply Subtype.ext
    simpa [x', y', commutatorElement_def] using hg
  · have hox : orderOf x' = orderOf a := Subgroup.orderOf_mk a ha_sgn
    have hoy : orderOf y' = orderOf y := Subgroup.orderOf_mk y hy_sgn
    rw [hox, hoy]
    exact coprime_order_of_pow_four_eq_one_of_odd ha4 hy_odd

/-- Conjugation invariance of `HasCoprimeCommRep`. -/
lemma HasCoprimeCommRep.conj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {s : ℤˣ} {g : Perm α} (h : HasCoprimeCommRep s g) :
    HasCoprimeCommRep s (e.permCongr g) := by
  rcases h with ⟨a, y, rfl, ha_sgn, ha4, hy_odd⟩
  let φ : Perm α ≃* Perm β := { e.permCongr with map_mul' := fun p q => by ext x; simp }
  have hφ : ∀ p : Perm α, φ p = e.permCongr p := fun _ => rfl
  refine ⟨φ a, φ y, ?_, ?_, ?_, ?_⟩
  · rw [← hφ, commutatorElement_def, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
  · rw [hφ, Perm.sign_permCongr]; exact ha_sgn
  · rw [← map_pow, ha4, map_one]
  · have ho : orderOf (φ y) = orderOf y := orderOf_injective φ.toMonoidHom φ.injective y
    rwa [ho]

/-- Disjoint sum (`Perm.sumCongr`) multiplies the signs and preserves `a^4 = 1` and odd `orderOf y`. -/
lemma HasCoprimeCommRep.sumCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {s₁ s₂ : ℤˣ} {g₁ : Perm α} {g₂ : Perm β}
    (h₁ : HasCoprimeCommRep s₁ g₁) (h₂ : HasCoprimeCommRep s₂ g₂) :
    HasCoprimeCommRep (s₁ * s₂) (Perm.sumCongr g₁ g₂) := by
  rcases h₁ with ⟨a₁, y₁, rfl, ha₁, ha₁4, hy₁⟩
  rcases h₂ with ⟨a₂, y₂, rfl, ha₂, ha₂4, hy₂⟩
  refine ⟨Perm.sumCongr a₁ a₂, Perm.sumCongr y₁ y₂, ?_, ?_, ?_, ?_⟩
  · ext x
    cases x <;> simp [commutatorElement_def]
  · rw [Perm.sign_sumCongr, ha₁, ha₂]
  · ext x
    have hpow : ∀ k : ℕ, (Perm.sumCongr a₁ a₂) ^ k = Perm.sumCongr (a₁ ^ k) (a₂ ^ k) := by
      intro k; induction k with
      | zero => ext z; cases z <;> rfl
      | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; ext z; cases z <;> rfl
    rw [hpow 4, ha₁4, ha₂4]
    cases x <;> rfl
  · have hpow : ∀ k : ℕ, (Perm.sumCongr y₁ y₂) ^ k = Perm.sumCongr (y₁ ^ k) (y₂ ^ k) := by
      intro k; induction k with
      | zero => ext z; cases z <;> rfl
      | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; ext z; cases z <;> rfl
    have hdvd : orderOf (Perm.sumCongr y₁ y₂) ∣ orderOf y₁ * orderOf y₂ := by
      apply orderOf_dvd_of_pow_eq_one
      rw [hpow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      ext z; cases z <;> rfl
    exact (hy₁.mul hy₂).of_dvd_nat hdvd

/-- Key sign-flip lever: if `u ≠ v` are fixed by `y`, and `a` has two disjoint 2-cycles
`(u, a u)` and `(v, a v)` (i.e. `a (a u) = u`, `a (a v) = v`, `a u ≠ u`, `a u ≠ v`, `a v ≠ u`, `a v ≠ v`),
then `a' = a * swap u v` satisfies `⁅a', y⁆ = ⁅a, y⁆`, `sign a' = -sign a`, and `a' ^ 4 = 1`. -/
lemma HasCoprimeCommRep.flipSign_of_two_swaps {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℤˣ} {g a y : Perm α}
    (hg : g = ⁅a, y⁆) (ha_sgn : Perm.sign a = s) (ha4 : a ^ 4 = 1) (hy_odd : Odd (orderOf y))
    {u v : α} (huv : u ≠ v)
    (hyu : y u = u) (hyv : y v = v)
    (haau : a (a u) = u) (haav : a (a v) = v)
    (hau_u : a u ≠ u) (hau_v : a u ≠ v) (hav_u : a v ≠ u) (hav_v : a v ≠ v) :
    HasCoprimeCommRep (-s) g := by
  let sw := Equiv.swap u v
  have hcomm : Commute sw y := by
    ext x
    simp only [Perm.mul_apply, sw]
    by_cases hxu : x = u
    · subst hxu; simp [hyu, hyv]
    · by_cases hxv : x = v
      · subst hxv; simp [hyu, hyv]
      · have hyx_u : y x ≠ u := fun h => hxu (y.injective (h.trans hyu.symm))
        have hyx_v : y x ≠ v := fun h => hxv (y.injective (h.trans hyv.symm))
        simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyx_u hyx_v]
  refine ⟨a * sw, y, ?_, ?_, ?_, hy_odd⟩
  · rw [hg, commutatorElement_def, commutatorElement_def]
    have hinv : (a * sw)⁻¹ = sw⁻¹ * a⁻¹ := mul_inv_rev a sw
    rw [hinv]
    have h1 : sw * y * sw⁻¹ = y := by
      rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
    calc a * y * a⁻¹ * y⁻¹ = a * (sw * y * sw⁻¹) * a⁻¹ * y⁻¹ := by rw [h1]
      _ = a * sw * y * (sw⁻¹ * a⁻¹) * y⁻¹ := by group
  · rw [map_mul, ha_sgn, Perm.sign_swap huv, mul_neg_one]
  · have hstep : ∀ x, (a * sw) x = a (sw x) := fun _ => rfl
    have hpow4 : ∀ x, ((a * sw) ^ 4) x = (a * sw) ((a * sw) ((a * sw) ((a * sw) x))) := by
      intro x; simp [pow_succ, Perm.mul_apply]
    ext x
    rw [hpow4, Perm.one_apply]
    by_cases hxu : x = u
    · subst hxu
      simp [hstep, sw, Equiv.swap_apply_of_ne_of_ne hav_u hav_v, haav,
        Equiv.swap_apply_of_ne_of_ne hau_u hau_v, haau]
    · by_cases hxv : x = v
      · subst hxv
        simp [hstep, sw, Equiv.swap_apply_of_ne_of_ne hau_u hau_v, haau,
          Equiv.swap_apply_of_ne_of_ne hav_u hav_v, haav]
      · by_cases hxau : x = a u
        · subst hxau
          simp [hstep, sw, Equiv.swap_apply_of_ne_of_ne hau_u hau_v, haau,
            Equiv.swap_apply_of_ne_of_ne hav_u hav_v, haav]
        · by_cases hxav : x = a v
          · subst hxav
            simp [hstep, sw, Equiv.swap_apply_of_ne_of_ne hav_u hav_v, haav,
              Equiv.swap_apply_of_ne_of_ne hau_u hau_v, haau]
          · have hnot : ∀ z, z ≠ u → z ≠ v → z ≠ a u → z ≠ a v →
                a z ≠ u ∧ a z ≠ v ∧ a z ≠ a u ∧ a z ≠ a v := by
              intro z h1 h2 h3 h4
              refine ⟨fun h => h3 (a.injective (h.trans haau.symm)),
                fun h => h4 (a.injective (h.trans haav.symm)),
                fun h => h1 (a.injective h), fun h => h2 (a.injective h)⟩
            have h1 := hnot x hxu hxv hxau hxav
            have h2 := hnot (a x) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
            have h3 := hnot (a (a x)) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
            simp only [hstep, sw,
              Equiv.swap_apply_of_ne_of_ne hxu hxv,
              Equiv.swap_apply_of_ne_of_ne h1.1 h1.2.1,
              Equiv.swap_apply_of_ne_of_ne h2.1 h2.2.1,
              Equiv.swap_apply_of_ne_of_ne h3.1 h3.2.1]
            have h4x : (a ^ 4) x = x := by rw [ha4]; rfl
            simpa [pow_succ, Perm.mul_apply] using h4x

-- ============================================================================
-- Small finite base blocks
-- ============================================================================

lemma rep_fixed_one : HasCoprimeCommRep 1 (1 : Perm (Fin 1)) := by
  refine ⟨1, 1, by simp, by simp, by simp, by simp⟩

lemma rep_fixed_two : HasCoprimeCommRep (-1) (1 : Perm (Fin 2)) := by
  refine ⟨Equiv.swap 0 1, 1, by simp, by rw [Perm.sign_swap (by decide)], by decide, by simp⟩

lemma rep_cycle3 : HasCoprimeCommRep (-1) (stdCycle 3) := by
  refine ⟨Equiv.swap 0 1, stdCycle 3, by decide, by rw [Perm.sign_swap (by decide)], by decide, ?_⟩
  have h3 : (stdCycle 3 : Perm (Fin 3)) ^ 3 = 1 := by decide
  exact (by decide : Odd 3).of_dvd_nat (orderOf_dvd_of_pow_eq_one h3)

lemma rep_pair_2_2_pos :
    HasCoprimeCommRep 1 (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) := by
  let a : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let y : Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 3 2
  refine ⟨a, y, by ext x; fin_cases x <;> decide, ?_, by ext x; fin_cases x <;> decide, ?_⟩
  · simp [a, Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3), Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
  · have h3 : y ^ 3 = 1 := by decide
    exact (by decide : Odd 3).of_dvd_nat (orderOf_dvd_of_pow_eq_one h3)

lemma rep_two_cycle3_neg :
    HasCoprimeCommRep (-1) (([0, 1, 2] : List (Fin 6)).formPerm * ([3, 4, 5] : List (Fin 6)).formPerm) := by
  let a : Perm (Fin 6) := ([2, 3, 4, 5] : List (Fin 6)).formPerm
  let y : Perm (Fin 6) := ([0, 3, 2] : List (Fin 6)).formPerm * ([1, 4, 5] : List (Fin 6)).formPerm
  refine ⟨a, y, by ext x; fin_cases x <;> decide, ?_, by ext x; fin_cases x <;> decide, ?_⟩
  · simp [a, List.formPerm_cons_cons]
  · have h3 : y ^ 3 = 1 := by decide
    exact (by decide : Odd 3).of_dvd_nat (orderOf_dvd_of_pow_eq_one h3)

lemma rep_cycle3_pair_2_2 :
    HasCoprimeCommRep 1 (([0, 1, 2] : List (Fin 7)).formPerm * (Equiv.swap 3 4 * Equiv.swap 5 6)) := by
  let a : Perm (Fin 7) := Equiv.swap 1 2 * Equiv.swap 5 6
  let y : Perm (Fin 7) :=
    { toFun := ![1, 3, 4, 5, 6, 2, 0]
      invFun := ![6, 0, 5, 1, 2, 3, 4]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨a, y, by ext x; fin_cases x <;> decide, ?_, by ext x; fin_cases x <;> decide, ?_⟩
  · simp [a, Perm.sign_swap (by decide : (1 : Fin 7) ≠ 2), Perm.sign_swap (by decide : (5 : Fin 7) ≠ 6)]
  · have h7 : y ^ 7 = 1 := by
      ext x
      have hs : (y ^ 7) x = y (y (y (y (y (y (y x)))))) := by simp [pow_succ, Perm.mul_apply]
      rw [hs, Perm.one_apply]; fin_cases x <;> decide
    exact (by decide : Odd 7).of_dvd_nat (orderOf_dvd_of_pow_eq_one h7)

lemma rep_cycle5_neg : HasCoprimeCommRep (-1) (stdCycle 5) := by
  let a : Perm (Fin 5) := ([1, 2, 4, 3] : List (Fin 5)).formPerm
  let y : Perm (Fin 5) := stdCycle 5
  refine ⟨a, y, by ext x; fin_cases x <;> decide, ?_, by ext x; fin_cases x <;> decide, ?_⟩
  · simp [a, List.formPerm_cons_cons]
  · have h5 : y ^ 5 = 1 := by ext x; fin_cases x <;> decide
    exact (by decide : Odd 5).of_dvd_nat (orderOf_dvd_of_pow_eq_one h5)

lemma rep_pair_2_4_neg :
    HasCoprimeCommRep (-1) (Equiv.swap (0 : Fin 6) 1 * ([2, 3, 4, 5] : List (Fin 6)).formPerm) := by
  let a : Perm (Fin 6) := ([1, 2, 3, 4] : List (Fin 6)).formPerm
  let y : Perm (Fin 6) := ([0, 2, 5, 3, 4] : List (Fin 6)).formPerm
  refine ⟨a, y, by ext x; fin_cases x <;> decide, ?_, by ext x; fin_cases x <;> decide, ?_⟩
  · simp [a, List.formPerm_cons_cons]
  · have h5 : y ^ 5 = 1 := by ext x; fin_cases x <;> decide
    exact (by decide : Odd 5).of_dvd_nat (orderOf_dvd_of_pow_eq_one h5)

end ShumyatskyAlt
