module

public import ShumyatskyAlt.EvenCyclePairs

/-!
# Shumyatsky (2015), Theorem 3.1: Alternating-group case of Kourovka 18.117

Proves that for every n ≥ 5, every element g ∈ alternatingGroup (Fin n) is a commutator
g = ⁅x, y⁆ of two elements x, y ∈ alternatingGroup (Fin n) of coprime orders.
-/

open scoped commutatorElement
open Equiv

@[expose] public section

namespace ShumyatskyAlt

/- Section 1: Direct sums of standard cycles -/

/-- Direct sum of Fin k over a list of cycle lengths. -/
abbrev directSumCycle : List ℕ → Type
  | [] => PEmpty
  | k :: ks => Fin k ⊕ directSumCycle ks

instance directSumCycleFintype : (L : List ℕ) → Fintype (directSumCycle L)
  | [] => inferInstanceAs (Fintype PEmpty)
  | k :: ks => @instFintypeSum (Fin k) (directSumCycle ks) inferInstance (directSumCycleFintype ks)

instance directSumCycleDecEq : (L : List ℕ) → DecidableEq (directSumCycle L)
  | [] => inferInstanceAs (DecidableEq PEmpty)
  | k :: ks => @instDecidableEqSum (Fin k) (directSumCycle ks) inferInstance (directSumCycleDecEq ks)

/-- Disjoint product of standard cycles of lengths given by L. -/
def directSumPerm : (L : List ℕ) → Perm (directSumCycle L)
  | [] => 1
  | k :: ks => Perm.sumCongr (stdCycle k) (directSumPerm ks)

lemma card_directSumCycle (L : List ℕ) : Fintype.card (directSumCycle L) = L.sum := by
  induction L with
  | nil => exact Fintype.card_pempty
  | cons k ks ih =>
    change Fintype.card (Fin k ⊕ directSumCycle ks) = k + ks.sum
    rw [Fintype.card_sum, Fintype.card_fin, ih]

/-- Equivalence directSumCycle (L₁ ++ L₂) ≃ directSumCycle L₁ ⊕ directSumCycle L₂. -/
def directSumAppendEquiv : (L₁ L₂ : List ℕ) →
    directSumCycle (L₁ ++ L₂) ≃ directSumCycle L₁ ⊕ directSumCycle L₂
  | [], L₂ => (Equiv.emptySum PEmpty (directSumCycle L₂)).symm
  | k :: ks, L₂ =>
    (Equiv.sumCongr (Equiv.refl (Fin k)) (directSumAppendEquiv ks L₂)).trans
      (Equiv.sumAssoc (Fin k) (directSumCycle ks) (directSumCycle L₂)).symm

lemma permCongr_directSumAppend (L₁ L₂ : List ℕ) :
    Equiv.permCongr (directSumAppendEquiv L₁ L₂) (directSumPerm (L₁ ++ L₂)) =
      Perm.sumCongr (directSumPerm L₁) (directSumPerm L₂) := by
  induction L₁ with
  | nil =>
    ext x
    rcases x with a | b
    · exact PEmpty.elim a
    · rfl
  | cons k ks ih =>
    ext x
    rw [Equiv.permCongr_apply]
    rcases x with (a | b) | c
    · rfl
    · have hih := congrArg (fun p : Perm (directSumCycle ks ⊕ directSumCycle L₂) => p (Sum.inl b)) ih
      rw [Equiv.permCongr_apply] at hih
      change (directSumAppendEquiv (k :: ks) L₂)
          (directSumPerm (k :: (ks ++ L₂)) ((directSumAppendEquiv (k :: ks) L₂).symm (Sum.inl (Sum.inr b)))) =
        Sum.inl (Sum.inr (directSumPerm ks b))
      simp only [directSumAppendEquiv, directSumPerm, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.sumAssoc_apply_inl_inr]
      rw [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.map_inr, Sum.map_inr, hih]
      rfl
    · have hih := congrArg (fun p : Perm (directSumCycle ks ⊕ directSumCycle L₂) => p (Sum.inr c)) ih
      rw [Equiv.permCongr_apply] at hih
      change (directSumAppendEquiv (k :: ks) L₂)
          (directSumPerm (k :: (ks ++ L₂)) ((directSumAppendEquiv (k :: ks) L₂).symm (Sum.inr c))) =
        Sum.inr (directSumPerm L₂ c)
      simp only [directSumAppendEquiv, directSumPerm, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.sumAssoc_apply_inr]
      rw [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.sumCongr_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.map_inr, Sum.map_inr, hih]
      rfl

lemma exists_equiv_directSum_of_listPerm {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) :
    ∃ e : directSumCycle L₁ ≃ directSumCycle L₂,
      Equiv.permCongr e (directSumPerm L₁) = directSumPerm L₂ := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, by ext x; exact PEmpty.elim x⟩
  | cons a hp ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨Equiv.sumCongr (Equiv.refl (Fin a)) e, ?_⟩
    ext x
    rw [Equiv.permCongr_apply]
    rcases x with x1 | x2
    · rfl
    · have hhe := congrArg (fun p : Perm _ => p x2) he
      rw [Equiv.permCongr_apply] at hhe
      simp only [directSumPerm, Equiv.sumCongr_apply, Equiv.sumCongr_symm,
        Sum.map_inr, hhe]
  | swap a b l =>
    let e : directSumCycle (b :: a :: l) ≃ directSumCycle (a :: b :: l) :=
      (Equiv.sumAssoc (Fin b) (Fin a) (directSumCycle l)).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm (Fin b) (Fin a)) (Equiv.refl (directSumCycle l))).trans
          (Equiv.sumAssoc (Fin a) (Fin b) (directSumCycle l)))
    refine ⟨e, ?_⟩
    ext x
    rcases x with x1 | (x2 | x3) <;> rfl
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1⟩
    rcases ih2 with ⟨e2, he2⟩
    refine ⟨e1.trans e2, ?_⟩
    ext x
    rw [Equiv.permCongr_apply, ← he2, Equiv.permCongr_apply, ← he1, Equiv.permCongr_apply]
    rfl

lemma rep_directSum_of_listPerm {s : ℤˣ} {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂)
    (h : HasCoprimeCommRep s (directSumPerm L₁)) :
    HasCoprimeCommRep s (directSumPerm L₂) := by
  rcases exists_equiv_directSum_of_listPerm hp with ⟨e, he⟩
  rw [← he]
  exact h.conj e

lemma rep_directSum_nil : HasCoprimeCommRep 1 (directSumPerm []) :=
  ⟨1, 1, by simp [directSumPerm], by simp, by simp, by simp⟩

lemma rep_directSum_cons {s₁ s₂ : ℤˣ} {k : ℕ} {ks : List ℕ}
    (h₁ : HasCoprimeCommRep s₁ (stdCycle k))
    (h₂ : HasCoprimeCommRep s₂ (directSumPerm ks)) :
    HasCoprimeCommRep (s₁ * s₂) (directSumPerm (k :: ks)) :=
  h₁.sumCongr h₂

lemma rep_directSum_append {s₁ s₂ : ℤˣ} {L₁ L₂ : List ℕ}
    (h₁ : HasCoprimeCommRep s₁ (directSumPerm L₁))
    (h₂ : HasCoprimeCommRep s₂ (directSumPerm L₂)) :
    HasCoprimeCommRep (s₁ * s₂) (directSumPerm (L₁ ++ L₂)) := by
  have hsum := h₁.sumCongr h₂
  rw [← permCongr_directSumAppend L₁ L₂] at hsum
  have hback := hsum.conj (directSumAppendEquiv L₁ L₂).symm
  have hcancel : Equiv.permCongr (directSumAppendEquiv L₁ L₂).symm
      (Equiv.permCongr (directSumAppendEquiv L₁ L₂) (directSumPerm (L₁ ++ L₂))) =
      directSumPerm (L₁ ++ L₂) := by
    ext x; simp [Equiv.permCongr_apply]
  rwa [hcancel] at hback

/- Section 2: Sign of stdCycle and directSumPerm -/

lemma sign_stdCycle (k : ℕ) (hk : 1 ≤ k) : Perm.sign (stdCycle k) = (-1 : ℤˣ) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : stdCycle 1 = 1 := by ext x; fin_cases x; rfl
    rw [h1]; simp
  | succ m hm ih =>
    have heq : stdCycle (m + 1) =
        swap (⟨0, by omega⟩ : Fin (m + 1)) ⟨m, by omega⟩ *
          Equiv.permCongr finSumFinEquiv (Perm.sumCongr (stdCycle m) (1 : Perm (Fin 1))) := by
      ext x
      rw [Perm.mul_apply, stdCycle_apply_val]
      by_cases hxm : x.val < m
      · have hxfin : x = finSumFinEquiv (Sum.inl ⟨x.val, hxm⟩) := by
          ext; simp [finSumFinEquiv_apply_left]
        rw [hxfin, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left]
        by_cases hlast : x.val + 1 = m
        · have hstd : stdCycle m ⟨x.val, hxm⟩ = ⟨0, by omega⟩ := by
            ext; rw [stdCycle_apply_val]; simp [hlast]
          rw [hstd]
          rw [finSumFinEquiv_apply_left]
          have h0 : Fin.castAdd 1 (⟨0, by omega⟩ : Fin m) = ⟨0, by omega⟩ := by ext; simp
          rw [h0, swap_apply_left]
          simp [hlast]
        · have hstd : stdCycle m ⟨x.val, hxm⟩ = ⟨x.val + 1, by omega⟩ := by
            ext; rw [stdCycle_apply_val]; simp [Nat.mod_eq_of_lt (by omega : x.val + 1 < m)]
          rw [hstd]
          have hne0 : Fin.castAdd 1 (⟨x.val + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hnem : Fin.castAdd 1 (⟨x.val + 1, by omega⟩ : Fin m) ≠ ⟨m, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [finSumFinEquiv_apply_left, swap_apply_of_ne_of_ne hne0 hnem]
          simp [Nat.mod_eq_of_lt (by omega : x.val + 1 < m + 1)]
      · have hxeq : x.val = m := by omega
        have hxfin : x = finSumFinEquiv (Sum.inr (0 : Fin 1)) := by
          ext; simp [finSumFinEquiv_apply_right, hxeq]
        rw [hxfin, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
          Sum.map_inr, Perm.one_apply, finSumFinEquiv_apply_right]
        have hm' : Fin.natAdd m (0 : Fin 1) = ⟨m, by omega⟩ := by ext; simp
        rw [hm', swap_apply_right]
        simp
    rw [heq, map_mul, Perm.sign_swap, Perm.sign_permCongr, Perm.sign_sumCongr, ih, map_one, mul_one]
    · rw [mul_comm, ← pow_succ]
      congr 1; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega

lemma sign_directSumPerm (L : List ℕ) (hL : ∀ k ∈ L, 1 ≤ k) :
    Perm.sign (directSumPerm L) = (-1 : ℤˣ) ^ (L.countP (fun k => decide (Even k))) := by
  induction L with
  | nil => simp [directSumPerm]
  | cons k ks ih =>
    have hk : 1 ≤ k := hL k (List.mem_cons_self)
    have hks : ∀ m ∈ ks, 1 ≤ m := fun m hm => hL m (List.mem_cons_of_mem k hm)
    rw [directSumPerm, Perm.sign_sumCongr, sign_stdCycle k hk, ih hks, List.countP_cons]
    rcases Nat.even_or_odd k with heven | hodd
    · have hdec : decide (Even k) = true := decide_eq_true heven
      have hodd' : Odd (k - 1) := by rcases heven with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
      rw [hdec, hodd'.neg_one_pow]
      simp [pow_succ, mul_comm]
    · have hdec : decide (Even k) = false := decide_eq_false (Nat.not_even_iff_odd.mpr hodd)
      have heven' : Even (k - 1) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r, by omega⟩
      rw [hdec, heven'.neg_one_pow]
      simp

lemma even_countP_even_of_sign_one (L : List ℕ) (hL : ∀ k ∈ L, 1 ≤ k)
    (hsgn : Perm.sign (directSumPerm L) = 1) :
    Even (L.countP (fun k => decide (Even k))) := by
  rw [sign_directSumPerm L hL] at hsgn
  rcases Nat.even_or_odd (L.countP (fun k => decide (Even k))) with h | h
  · exact h
  · rw [h.neg_one_pow] at hsgn
    exact absurd hsgn (by decide)

/- Section 3: Orbit/cycle decomposition of any permutation on a Fintype -/

lemma exists_cycle_decomp {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α) :
    ∃ (L : List ℕ) (e : α ≃ directSumCycle L),
      (∀ k ∈ L, 1 ≤ k) ∧ Equiv.permCongr e g = directSumPerm L := by
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
      refine ⟨[], Equiv.equivOfIsEmpty α PEmpty, by simp, ?_⟩
      ext x; exact PEmpty.elim x
    · have : Nonempty α := Fintype.card_pos_iff.mp (hn ▸ hpos)
      obtain ⟨x₀⟩ := ‹Nonempty α›
      -- Orbit of x₀ under g
      let k : ℕ := Function.minimalPeriod g x₀
      have hfin : ∃ m > 0, (g ^ m) x₀ = x₀ := by
        refine ⟨orderOf g, orderOf_pos g, ?_⟩
        rw [pow_orderOf_eq_one, Perm.one_apply]
      have hk_pos : 0 < k := by
        rcases hfin with ⟨m, hm, hgm⟩
        have hper : Function.IsPeriodicPt g m x₀ := by
          simpa [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using hgm
        exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨m, hm, hper⟩
      have hstep : ∀ i : ℕ, g ((g ^ i) x₀) = (g ^ (i + 1)) x₀ := fun i => by
        rw [pow_succ', Perm.mul_apply]
      have hpow_k : (g ^ k) x₀ = x₀ := by
        have hp : g^[k] x₀ = x₀ := Function.isPeriodicPt_minimalPeriod g x₀
        rwa [← Perm.coe_pow] at hp
      let orbFn : Fin k → α := fun i => (g ^ i.val) x₀
      have horb_inj : Function.Injective orbFn := by
        intro a b hab
        ext
        have h := Function.iterate_injOn_Iio_minimalPeriod (f := g) (x := x₀)
        have ha : a.val ∈ Set.Iio k := a.isLt
        have hb : b.val ∈ Set.Iio k := b.isLt
        have hab' : g^[a.val] x₀ = g^[b.val] x₀ := by
          simpa [orbFn, Perm.coe_pow] using hab
        exact h ha hb hab'
      let S : Finset α := Finset.univ.image orbFn
      have hx₀_mem : x₀ ∈ S := by
        refine Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, ?_⟩
        simp [orbFn]
      have hS_inv : ∀ x, x ∈ S ↔ g x ∈ S := by
        intro x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          refine Finset.mem_image.mpr ⟨stdCycle k i, Finset.mem_univ _, ?_⟩
          dsimp [orbFn]
          rw [stdCycle_apply_val]
          by_cases hlast : i.val + 1 = k
          · rw [hlast, Nat.mod_self, pow_zero, Perm.one_apply]
            have hk1 : (g ^ (i.val + 1)) x₀ = x₀ := by rw [hlast]; exact hpow_k
            rw [← Perm.mul_apply, ← pow_succ', hk1]
          · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k), pow_succ', Perm.mul_apply]
        · intro hgx
          rcases Finset.mem_image.mp hgx with ⟨i, _, hi⟩
          have hi' : g ((g ^ ((stdCycle k).symm i).val) x₀) = (g ^ i.val) x₀ := by
            have hstep' : ∀ j : Fin k, g (orbFn j) = orbFn (stdCycle k j) := fun j => by
              dsimp [orbFn]; rw [stdCycle_apply_val]
              by_cases hlast : j.val + 1 = k
              · rw [hlast, Nat.mod_self, pow_zero, Perm.one_apply]
                have hk1 : (g ^ (j.val + 1)) x₀ = x₀ := by rw [hlast]; exact hpow_k
                rw [← Perm.mul_apply, ← pow_succ', hk1]
              · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < k), pow_succ', Perm.mul_apply]
            have := hstep' ((stdCycle k).symm i)
            simpa [orbFn] using this
          have hx_eq : x = orbFn ((stdCycle k).symm i) := g.injective (hi.symm.trans hi'.symm)
          rw [hx_eq]
          exact Finset.mem_image.mpr ⟨(stdCycle k).symm i, Finset.mem_univ _, rfl⟩
      -- Restrict g to Sᶜ
      let β := { x : α // x ∉ S }
      have hcard_lt : Fintype.card β < n := by
        rw [← hn]
        have hlt : Fintype.card { x : α // x ∉ S } < Fintype.card α := by
          rw [Fintype.card_subtype_compl]
          have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
          have hSle : S.card ≤ Fintype.card α := Finset.card_le_univ S
          have hcardS : Fintype.card { x : α // x ∈ S } = S.card := Fintype.card_coe S
          omega
        exact hlt
      let gβ : Perm β :=
        { toFun := fun x => ⟨g x.val, fun h => x.property ((hS_inv x.val).mpr h)⟩
          invFun := fun x => ⟨g⁻¹ x.val, fun h => x.property (by
            have := (hS_inv (g⁻¹ x.val)).mp h
            simpa using this)⟩
          left_inv := fun x => by ext; simp
          right_inv := fun x => by ext; simp }
      obtain ⟨ks, eβ, hks, heβ⟩ := ih (Fintype.card β) hcard_lt gβ rfl
      -- Equivalence Fin k ≃ { x : α // x ∈ S }
      let eS : { x : α // x ∈ S } ≃ Fin k :=
        (Equiv.ofBijective (fun i : Fin k => (⟨orbFn i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : { x : α // x ∈ S }))
          ⟨fun a b h => horb_inj (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
             exact ⟨i, rfl⟩⟩).symm
      let eSplit : α ≃ { x : α // x ∈ S } ⊕ β := (Equiv.sumCompl (· ∈ S)).symm
      let eTotal : α ≃ directSumCycle (k :: ks) :=
        eSplit.trans (Equiv.sumCongr eS eβ)
      refine ⟨k :: ks, eTotal, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · exact hks m hm'
      · ext y
        rw [Equiv.permCongr_apply]
        rcases y with i | z
        · -- Left branch: Fin k
          have hsym_any : ∀ j : Fin k, eTotal.symm (Sum.inl j) = orbFn j := fun j => rfl
          have hstep' : g (orbFn i) = orbFn (stdCycle k i) := by
            dsimp [orbFn]; rw [stdCycle_apply_val]
            by_cases hlast : i.val + 1 = k
            · rw [hlast, Nat.mod_self, pow_zero, Perm.one_apply]
              have hk1 : (g ^ (i.val + 1)) x₀ = x₀ := by rw [hlast]; exact hpow_k
              rw [← Perm.mul_apply, ← pow_succ', hk1]
            · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k), pow_succ', Perm.mul_apply]
          have hfwd : eTotal (orbFn (stdCycle k i)) = Sum.inl (stdCycle k i) := by
            rw [← hsym_any (stdCycle k i), Equiv.apply_symm_apply]
          rw [hsym_any i, hstep', hfwd]
          rfl
        · -- Right branch: directSumCycle ks
          have hsym_any : ∀ w : directSumCycle ks, eTotal.symm (Sum.inr w) = (eβ.symm w).val :=
            fun _ => rfl
          have hgval : g (eβ.symm z).val = (gβ (eβ.symm z)).val := rfl
          have hfwd : ∀ w : β, eTotal w.val = Sum.inr (eβ w) := fun w => by
            have hw : w.val = eTotal.symm (Sum.inr (eβ w)) := by
              rw [hsym_any (eβ w), Equiv.symm_apply_apply]
            rw [hw, Equiv.apply_symm_apply]
          have hheβ := congrArg (fun p : Perm (directSumCycle ks) => p z) heβ
          rw [Equiv.permCongr_apply] at hheβ
          rw [hsym_any z, hgval, hfwd, hheβ]
          rfl

/- Section 4: Building blocks on directSumPerm -/

lemma rep_directSum_one : HasCoprimeCommRep 1 (stdCycle 1) := by
  have h1 : stdCycle 1 = 1 := by ext x; fin_cases x; rfl
  rw [h1]; exact rep_fixed_one

lemma rep_directSum_ones (m : ℕ) : HasCoprimeCommRep 1 (directSumPerm (List.replicate m 1)) := by
  induction m with
  | zero => exact rep_directSum_nil
  | succ m ih =>
    simpa [List.replicate_succ] using rep_directSum_cons rep_directSum_one ih

lemma rep_directSum_two_ones_neg : HasCoprimeCommRep (-1) (directSumPerm [1, 1]) := by
  let e : Fin 2 ≃ directSumCycle [1, 1] :=
    { toFun := fun x => if x.val = 0 then Sum.inl 0 else Sum.inr (Sum.inl 0)
      invFun := fun y => match y with | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr a) => PEmpty.elim a
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun y => by
        rcases y with a | (b | c)
        · fin_cases a; rfl
        · fin_cases b; rfl
        · exact PEmpty.elim c }
  have hconj : Equiv.permCongr e (1 : Perm (Fin 2)) = directSumPerm [1, 1] := by
    ext y
    rcases y with a | (b | c)
    · fin_cases a; rfl
    · fin_cases b; rfl
    · exact PEmpty.elim c
  rw [← hconj]
  exact rep_fixed_two.conj e

lemma rep_directSum_two_threes_neg : HasCoprimeCommRep (-1) (directSumPerm [3, 3]) := by
  let e : Fin 6 ≃ directSumCycle [3, 3] :=
    { toFun := fun x =>
        if h : x.val < 3 then Sum.inl ⟨x.val, h⟩
        else Sum.inr (Sum.inl ⟨x.val - 3, by omega⟩)
      invFun := fun y => match y with
        | Sum.inl a => ⟨a.val, by omega⟩
        | Sum.inr (Sum.inl b) => ⟨b.val + 3, by omega⟩
        | Sum.inr (Sum.inr c) => PEmpty.elim c
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun y => by
        rcases y with a | (b | c)
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl
        · exact PEmpty.elim c }
  have hconj : Equiv.permCongr e
      (([0, 1, 2] : List (Fin 6)).formPerm * ([3, 4, 5] : List (Fin 6)).formPerm) =
      directSumPerm [3, 3] := by
    ext y
    rcases y with a | (b | c)
    · fin_cases a <;> decide
    · fin_cases b <;> decide
    · exact PEmpty.elim c
  rw [← hconj]
  exact rep_two_cycle3_neg.conj e

lemma rep_directSum_3_2_2_pos : HasCoprimeCommRep 1 (directSumPerm [3, 2, 2]) := by
  let e : Fin 7 ≃ directSumCycle [3, 2, 2] :=
    { toFun := fun x =>
        if h1 : x.val < 3 then Sum.inl ⟨x.val, h1⟩
        else if h2 : x.val < 5 then Sum.inr (Sum.inl ⟨x.val - 3, by omega⟩)
        else Sum.inr (Sum.inr (Sum.inl ⟨x.val - 5, by omega⟩))
      invFun := fun y => match y with
        | Sum.inl a => ⟨a.val, by omega⟩
        | Sum.inr (Sum.inl b) => ⟨b.val + 3, by omega⟩
        | Sum.inr (Sum.inr (Sum.inl c)) => ⟨c.val + 5, by omega⟩
        | Sum.inr (Sum.inr (Sum.inr d)) => PEmpty.elim d
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun y => by
        rcases y with a | (b | (c | d))
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl
        · fin_cases c <;> rfl
        · exact PEmpty.elim d }
  have hconj : Equiv.permCongr e
      (([0, 1, 2] : List (Fin 7)).formPerm * (Equiv.swap 3 4 * Equiv.swap 5 6)) =
      directSumPerm [3, 2, 2] := by
    ext y
    rcases y with a | (b | (c | d))
    · fin_cases a <;> decide
    · fin_cases b <;> decide
    · fin_cases c <;> decide
    · exact PEmpty.elim d
  rw [← hconj]
  exact rep_cycle3_pair_2_2.conj e

lemma rep_directSum_pair_even {a b : ℕ} (ha : Even a ∧ 2 ≤ a) (hb : Even b ∧ 2 ≤ b)
    (s : ℤˣ) (hs : s = 1 ∨ ¬(a = 2 ∧ b = 2)) :
    HasCoprimeCommRep s (directSumPerm [a, b]) := by
  have hpair_ordered : ∀ {x y : ℕ}, Even x ∧ 2 ≤ x → Even y ∧ 2 ≤ y → x ≤ y →
      (s = 1 ∨ ¬(x = 2 ∧ y = 2)) → HasCoprimeCommRep s (directSumPerm [x, y]) := by
    intro x y ⟨⟨i, hxi⟩, hx2⟩ ⟨⟨j, hyj⟩, hy2⟩ hxy hcond
    have hx' : x = 2 * i := by omega
    have hy' : y = 2 * j := by omega
    subst hx'; subst hy'
    have hrep := rep_evenPair i j (by omega) (by omega) s (by
      rcases hcond with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (fun ⟨h1, h2⟩ => hne ⟨by omega, by omega⟩))
    let e : (Fin (2 * i) ⊕ Fin (2 * j)) ≃ directSumCycle [2 * i, 2 * j] :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.sumEmpty (Fin (2 * j)) PEmpty).symm
    have hconj : Equiv.permCongr e (Perm.sumCongr (stdCycle (2 * i)) (stdCycle (2 * j))) =
        directSumPerm [2 * i, 2 * j] := by
      ext z
      rcases z with z1 | (z2 | z3)
      · rfl
      · rfl
      · exact PEmpty.elim z3
    rw [← hconj]
    exact hrep.conj e
  rcases le_total a b with hab | hba
  · exact hpair_ordered ha hb hab hs
  · have hswap := hpair_ordered hb ha hba (by
      rcases hs with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (fun ⟨h1, h2⟩ => hne ⟨h2, h1⟩))
    exact rep_directSum_of_listPerm (List.Perm.swap a b []) hswap

lemma rep_directSum_odd5 (L : List ℕ) (hL : ∀ k ∈ L, Odd k ∧ 5 ≤ k) :
    HasCoprimeCommRep 1 (directSumPerm L) := by
  induction L with
  | nil => exact rep_directSum_nil
  | cons k ks ih =>
    rcases hL k List.mem_cons_self with ⟨⟨m, rfl⟩, hk5⟩
    have h1 := rep_oddCycle m (by omega) 1
    have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simpa using rep_directSum_cons h1 h2

lemma rep_directSum_even_list (L : List ℕ) (hL : ∀ k ∈ L, Even k ∧ 2 ≤ k) (hlen : Even L.length) :
    HasCoprimeCommRep 1 (directSumPerm L) := by
  match L with
  | [] => exact rep_directSum_nil
  | [a] =>
    exfalso; rcases hlen with ⟨r, hr⟩; simp at hr; omega
  | a :: b :: rest =>
    have ha := hL a List.mem_cons_self
    have hb := hL b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ k ∈ rest, Even k ∧ 2 ≤ k :=
      fun k hk => hL k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
    have hlen' : Even rest.length := by
      rcases hlen with ⟨r, hr⟩
      simp at hr
      exact ⟨r - 1, by omega⟩
    have h1 := rep_directSum_pair_even ha hb 1 (Or.inl rfl)
    have h2 := rep_directSum_even_list rest hrest hlen'
    have happ := rep_directSum_append h1 h2
    simpa using happ

lemma rep_directSum_threes_even (m : ℕ) :
    HasCoprimeCommRep 1 (directSumPerm (List.replicate (2 * m) 3)) := by
  induction m with
  | zero => exact rep_directSum_nil
  | succ m ih =>
    have hrep : List.replicate (2 * (m + 1)) 3 = 3 :: 3 :: List.replicate (2 * m) 3 := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    rw [hrep]
    have h1 := rep_directSum_cons rep_cycle3 (rep_directSum_cons rep_cycle3 ih)
    simpa using h1

/- Section 5: Global parity dispatch for any cycle list with sum ≥ 5 and even count of even cycles -/

lemma list_perm_partition_four (L : List ℕ) (hL : ∀ k ∈ L, 1 ≤ k) :
    ∃ (L1 L3 Lodd5 Leven : List ℕ),
      L.Perm (L1 ++ L3 ++ Lodd5 ++ Leven) ∧
      (∀ k ∈ L1, k = 1) ∧
      (∀ k ∈ L3, k = 3) ∧
      (∀ k ∈ Lodd5, Odd k ∧ 5 ≤ k) ∧
      (∀ k ∈ Leven, Even k ∧ 2 ≤ k) := by
  induction L with
  | nil =>
    exact ⟨[], [], [], [], List.Perm.refl _, by simp, by simp, by simp, by simp⟩
  | cons k ks ih =>
    have hk : 1 ≤ k := hL k List.mem_cons_self
    rcases ih (fun m hm => hL m (List.mem_cons_of_mem _ hm)) with
      ⟨L1, L3, Lodd5, Leven, hp, h1, h3, h5, hev⟩
    rcases Nat.even_or_odd k with hek | hok
    · refine ⟨L1, L3, Lodd5, k :: Leven, ?_, h1, h3, h5, ?_⟩
      · have hp1 : (k :: ks).Perm (k :: (L1 ++ L3 ++ Lodd5 ++ Leven)) := hp.cons k
        have hp2 : (k :: (L1 ++ L3 ++ Lodd5 ++ Leven)).Perm
            (L1 ++ L3 ++ Lodd5 ++ (k :: Leven)) := by
          simpa [List.append_assoc] using
            (List.perm_middle (a := k) (l₁ := L1 ++ L3 ++ Lodd5) (l₂ := Leven)).symm
        exact hp1.trans hp2
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hek, by rcases hek with ⟨r, rfl⟩; omega⟩
        · exact hev m hm'
    · by_cases hk1 : k = 1
      · refine ⟨k :: L1, L3, Lodd5, Leven, ?_, ?_, h3, h5, hev⟩
        · simpa [List.cons_append] using hp.cons k
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hk1
          · exact h1 m hm'
      · by_cases hk3 : k = 3
        · refine ⟨L1, k :: L3, Lodd5, Leven, ?_, h1, ?_, h5, hev⟩
          · have hp1 : (k :: ks).Perm (k :: (L1 ++ L3 ++ Lodd5 ++ Leven)) := hp.cons k
            have hp2 : (k :: (L1 ++ (L3 ++ Lodd5 ++ Leven))).Perm
                (L1 ++ (k :: (L3 ++ Lodd5 ++ Leven))) :=
              (List.perm_middle (a := k) (l₁ := L1) (l₂ := L3 ++ Lodd5 ++ Leven)).symm
            simpa [List.append_assoc] using hp1.trans (by simpa [List.append_assoc] using hp2)
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hk3
            · exact h3 m hm'
        · have hk5 : 5 ≤ k := by rcases hok with ⟨r, rfl⟩; omega
          refine ⟨L1, L3, k :: Lodd5, Leven, ?_, h1, h3, ?_, hev⟩
          · have hp1 : (k :: ks).Perm (k :: (L1 ++ L3 ++ Lodd5 ++ Leven)) := hp.cons k
            have hp2 : (k :: ((L1 ++ L3) ++ (Lodd5 ++ Leven))).Perm
                ((L1 ++ L3) ++ (k :: (Lodd5 ++ Leven))) :=
              (List.perm_middle (a := k) (l₁ := L1 ++ L3) (l₂ := Lodd5 ++ Leven)).symm
            simpa [List.append_assoc] using hp1.trans (by simpa [List.append_assoc] using hp2)
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨hok, hk5⟩
            · exact h5 m hm'

lemma list_eq_replicate_of_forall_eq {α : Type*} (L : List α) (c : α) (h : ∀ x ∈ L, x = c) :
    L = List.replicate L.length c := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = c := h x List.mem_cons_self
    have hxs : xs = List.replicate xs.length c := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [hx, List.length_cons, List.replicate_succ, ← hxs]

lemma rep_directSum_of_even_ge_five (L : List ℕ) (hL : ∀ k ∈ L, 1 ≤ k)
    (hsum : 5 ≤ L.sum) (heven : Even (L.countP (fun k => decide (Even k)))) :
    HasCoprimeCommRep 1 (directSumPerm L) := by
  rcases list_perm_partition_four L hL with ⟨L1, L3, Lodd5, Leven, hp, h1, h3, h5, hev⟩
  -- Transfer problem to L1 ++ L3 ++ Lodd5 ++ Leven
  suffices hmain : HasCoprimeCommRep 1 (directSumPerm (L1 ++ L3 ++ Lodd5 ++ Leven)) by
    exact rep_directSum_of_listPerm hp.symm hmain
  have hsum' : 5 ≤ L1.sum + L3.sum + Lodd5.sum + Leven.sum := by
    have := hp.sum_eq
    simp only [List.sum_append] at this
    omega
  have hlen_even : Even Leven.length := by
    have hcp := hp.countP_eq (fun k => decide (Even k))
    rw [hcp] at heven
    have hc1 : L1.countP (fun k => decide (Even k)) = 0 := by
      rw [List.countP_eq_zero]
      intro k hk; rw [h1 k hk]; decide
    have hc3 : L3.countP (fun k => decide (Even k)) = 0 := by
      rw [List.countP_eq_zero]
      intro k hk; rw [h3 k hk]; decide
    have hc5 : Lodd5.countP (fun k => decide (Even k)) = 0 := by
      rw [List.countP_eq_zero]
      intro k hk; simp [Nat.not_even_iff_odd.mpr (h5 k hk).1]
    have hcev : Leven.countP (fun k => decide (Even k)) = Leven.length := by
      rw [List.countP_eq_length]
      intro k hk; exact decide_eq_true (hev k hk).1
    simp only [List.countP_append, hc1, hc3, hc5, hcev, zero_add] at heven
    exact heven
  have hL1_eq : L1 = List.replicate L1.length 1 := list_eq_replicate_of_forall_eq L1 1 h1
  have hL3_eq : L3 = List.replicate L3.length 3 := list_eq_replicate_of_forall_eq L3 3 h3
  have hrep1 : HasCoprimeCommRep 1 (directSumPerm L1) := by
    rw [hL1_eq]; exact rep_directSum_ones L1.length
  have hrep5 : HasCoprimeCommRep 1 (directSumPerm Lodd5) := rep_directSum_odd5 Lodd5 h5
  have hrepev : HasCoprimeCommRep 1 (directSumPerm Leven) :=
    rep_directSum_even_list Leven hev hlen_even
  rcases Nat.even_or_odd L3.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even number of 3-cycles
    have hrep3 : HasCoprimeCommRep 1 (directSumPerm L3) := by
      rw [hL3_eq, show L3.length = 2 * m by omega]
      exact rep_directSum_threes_even m
    have h13 := rep_directSum_append hrep1 hrep3
    have h135 := rep_directSum_append h13 hrep5
    have h135e := rep_directSum_append h135 hrepev
    simpa using h135e
  · -- Odd number of 3-cycles: L3.length = 2 * m + 1
    by_cases hm1 : 1 ≤ m
    · -- Case 1: at least three 3-cycles
      have hL3_split : L3 = 3 :: ([3, 3] ++ List.replicate (2 * (m - 1)) 3) := by
        rw [hL3_eq, show L3.length = 2 * (m - 1) + 1 + 1 + 1 by omega]
        simp [List.replicate_succ]
      have hrep3 : HasCoprimeCommRep 1 (directSumPerm L3) := by
        rw [hL3_split]
        have htail := rep_directSum_append rep_directSum_two_threes_neg
          (rep_directSum_threes_even (m - 1))
        have hfull := rep_directSum_cons rep_cycle3 htail
        simpa using hfull
      have h13 := rep_directSum_append hrep1 hrep3
      have h135 := rep_directSum_append h13 hrep5
      have h135e := rep_directSum_append h135 hrepev
      simpa using h135e
    · -- m = 0, so L3 = [3]
      have hm0 : m = 0 := by omega
      have hL3_one : L3 = [3] := by rw [hL3_eq, hm, hm0]; rfl
      by_cases hL1_ge2 : 2 ≤ L1.length
      · -- Case 2: at least two fixed points -> pair [1, 1] (s = -1) with [3] (s = -1)
        have hL1_split : L1 = [1, 1] ++ List.replicate (L1.length - 2) 1 := by
          rw [hL1_eq, show L1.length = (L1.length - 2) + 1 + 1 by omega]
          simp [List.replicate_succ]
        have hrep1_neg : HasCoprimeCommRep (-1) (directSumPerm L1) := by
          rw [hL1_split]
          simpa using rep_directSum_append rep_directSum_two_ones_neg
            (rep_directSum_ones (L1.length - 2))
        have hrep3_neg : HasCoprimeCommRep (-1) (directSumPerm L3) := by
          rw [hL3_one]
          simpa using rep_directSum_cons rep_cycle3 rep_directSum_nil
        have h13 := rep_directSum_append hrep1_neg hrep3_neg
        have h135 := rep_directSum_append h13 hrep5
        have h135e := rep_directSum_append h135 hrepev
        simpa using h135e
      · -- Now L1.length ≤ 1
        match Lodd5 with
        | k :: rest5 =>
          -- Case 3: an odd cycle k ≥ 5 -> give [k] sign -1 and [3] sign -1
          rcases h5 k List.mem_cons_self with ⟨⟨r, rfl⟩, hk5⟩
          have hrep5_neg : HasCoprimeCommRep (-1) (directSumPerm ((2 * r + 1) :: rest5)) := by
            have hhead := rep_oddCycle r (by omega) (-1)
            have htail := rep_directSum_odd5 rest5 (fun x hx => h5 x (List.mem_cons_of_mem _ hx))
            simpa using rep_directSum_cons hhead htail
          have hrep3_neg : HasCoprimeCommRep (-1) (directSumPerm L3) := by
            rw [hL3_one]
            simpa using rep_directSum_cons rep_cycle3 rep_directSum_nil
          have h35 := rep_directSum_append hrep3_neg hrep5_neg
          have h135 := rep_directSum_append hrep1 h35
          have h135e := rep_directSum_append h135 hrepev
          have hperm_assoc : (L1 ++ (L3 ++ ((2 * r + 1) :: rest5)) ++ Leven).Perm
              (L1 ++ L3 ++ ((2 * r + 1) :: rest5) ++ Leven) := by
            simp [List.append_assoc]
          exact rep_directSum_of_listPerm hperm_assoc (by simpa using h135e)
        | [] =>
          -- Now Lodd5 = [], so Leven must be nonempty!
          match Leven with
          | [] =>
            exfalso
            have hsum1 : L1.sum = L1.length := by
              conv_lhs => rw [hL1_eq]
              simp
            have hsum3 : L3.sum = 3 := by rw [hL3_one]; rfl
            simp at hsum'
            omega
          | [a] =>
            exfalso; rcases hlen_even with ⟨r, hr⟩; simp at hr; omega
          | a :: b :: restEv =>
            have ha := hev a List.mem_cons_self
            have hb := hev b (List.mem_cons_of_mem _ List.mem_cons_self)
            have hrestEv : ∀ k ∈ restEv, Even k ∧ 2 ≤ k :=
              fun k hk => hev k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
            have hlen_rest : Even restEv.length := by
              rcases hlen_even with ⟨r, hr⟩; simp at hr; exact ⟨r - 1, by omega⟩
            have hrep_restEv := rep_directSum_even_list restEv hrestEv hlen_rest
            by_cases hab2 : a = 2 ∧ b = 2
            · -- Case 4a: combine [3, 2, 2] into one s = 1 block!
              rcases hab2 with ⟨rfl, rfl⟩
              rw [hL3_one]
              have hblock : HasCoprimeCommRep 1 (directSumPerm (([3, 2, 2] ++ restEv))) := by
                simpa using rep_directSum_append rep_directSum_3_2_2_pos hrep_restEv
              have hfull : HasCoprimeCommRep 1 (directSumPerm (L1 ++ ([3, 2, 2] ++ restEv))) := by
                simpa using rep_directSum_append hrep1 hblock
              have hpeq : L1 ++ ([3, 2, 2] ++ restEv) = L1 ++ [3] ++ [] ++ (2 :: 2 :: restEv) := by
                simp [List.append_assoc]
              rwa [hpeq] at hfull
            · -- Case 4b: pair [a, b] with s = -1 and [3] with s = -1!
              have hrep_ab_neg := rep_directSum_pair_even ha hb (-1) (Or.inr hab2)
              have hrep_ev_neg : HasCoprimeCommRep (-1) (directSumPerm (a :: b :: restEv)) := by
                simpa using rep_directSum_append hrep_ab_neg hrep_restEv
              have hrep3_neg : HasCoprimeCommRep (-1) (directSumPerm L3) := by
                rw [hL3_one]
                simpa using rep_directSum_cons rep_cycle3 rep_directSum_nil
              have h3e := rep_directSum_append hrep3_neg hrep_ev_neg
              have hfull := rep_directSum_append hrep1 h3e
              have hpeq : L1 ++ (L3 ++ (a :: b :: restEv)) =
                  L1 ++ L3 ++ [] ++ (a :: b :: restEv) := by
                simp [List.append_assoc]
              rw [← hpeq]
              simpa using hfull

/- Section 6: Final theorem matching google-deepmind/formal-conjectures -/

theorem kourovka_18_117_variants_alternating (n : ℕ) (hn : 5 ≤ n) :
    ∀ g : alternatingGroup (Fin n), ∃ x y : alternatingGroup (Fin n),
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  intro g
  apply exists_coprime_comm_of_rep g
  obtain ⟨L, e, hL, he⟩ := exists_cycle_decomp g.val
  have hsum : 5 ≤ L.sum := by
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, card_directSumCycle] at hcard
    omega
  have hsgn : Perm.sign (directSumPerm L) = 1 := by
    rw [← he, Perm.sign_permCongr]
    exact Perm.mem_alternatingGroup.mp g.property
  have heven := even_countP_even_of_sign_one L hL hsgn
  have hrep := rep_directSum_of_even_ge_five L hL hsum heven
  have hback := hrep.conj e.symm
  rw [← he] at hback
  have hcancel : Equiv.permCongr e.symm (Equiv.permCongr e g.val) = g.val := by
    ext x; simp [Equiv.permCongr_apply]
  rwa [hcancel] at hback

end ShumyatskyAlt

#print axioms ShumyatskyAlt.kourovka_18_117_variants_alternating

