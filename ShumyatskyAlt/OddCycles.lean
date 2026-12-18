module

public import ShumyatskyAlt.Core

/-!
# Odd-cycle commutator representations

Proves rep_oddCycle: every odd cycle stdCycle (2 * m + 1) with m ≥ 2 admits a
HasCoprimeCommRep s for both signs s = 1 and s = -1.
-/

open scoped commutatorElement
open Equiv

@[expose] public section

namespace ShumyatskyAlt

lemma stdCycle_apply_val (n : ℕ) (i : Fin n) :
    (stdCycle n i).val = (i.val + 1) % n := by
  simp only [stdCycle, Equiv.coe_fn_mk]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]

lemma stdCycle_pow_apply (n : ℕ) (k : ℕ) (i : Fin n) :
    ((stdCycle n ^ k) i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, stdCycle_apply_val, ih]
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma stdCycle_pow_self (n : ℕ) : stdCycle n ^ n = 1 := by
  ext i
  rw [stdCycle_pow_apply, Perm.one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Product of k swaps (f j, g j) for j < k. -/
def swapProd {α : Type*} [DecidableEq α] (f g : ℕ → α) : ℕ → Perm α
  | 0 => 1
  | k + 1 => swapProd f g k * swap (f k) (g k)

lemma sign_swapProd {α : Type*} [DecidableEq α] [Fintype α]
    (f g : ℕ → α) (k : ℕ) (hfg : ∀ j < k, f j ≠ g j) :
    Perm.sign (swapProd f g k) = (-1 : ℤˣ) ^ k := by
  induction k with
  | zero => simp [swapProd]
  | succ k ih =>
    rw [swapProd, map_mul, ih (fun j hj => hfg j (Nat.lt_succ_of_lt hj)),
      Perm.sign_swap (hfg k (Nat.lt_succ_self k)), pow_succ]

lemma odd_orderOf_of_pow_eq_one {G : Type*} [Group G] {g : G} {d : ℕ}
    (hd : Odd d) (hg : g ^ d = 1) : Odd (orderOf g) :=
  hd.of_dvd_nat (orderOf_dvd_of_pow_eq_one hg)

lemma pow_four_eq_one_of_mul_self {G : Type*} [Group G] {a : G} (h : a * a = 1) :
    a ^ 4 = 1 := by
  have : a ^ 4 = (a * a) * (a * a) := by
    simp only [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this, h, mul_one]

/-- If y acts as stdCycle d on the image of φ : Fin d → α and fixes everything
outside Set.range φ, then y ^ d = 1. -/
lemma pow_eq_one_of_cycle_embed {α : Type*} {d : ℕ} (y : Perm α) (φ : Fin d → α)
    (hstep : ∀ t : Fin d, y (φ t) = φ (stdCycle d t))
    (hfix : ∀ x : α, (∀ t : Fin d, x ≠ φ t) → y x = x) :
    y ^ d = 1 := by
  have hpow_img : ∀ (k : ℕ) (t : Fin d), (y ^ k) (φ t) = φ ((stdCycle d ^ k) t) := by
    intro k
    induction k with
    | zero => intro t; rfl
    | succ k ih =>
      intro t
      rw [pow_succ', Perm.mul_apply, ih, hstep, pow_succ', Perm.mul_apply]
  have hpow_fix : ∀ (k : ℕ) (x : α), (∀ t : Fin d, x ≠ φ t) → (y ^ k) x = x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [pow_succ', Perm.mul_apply, ih x hx, hfix x hx]
  ext x
  by_cases hx : ∃ t : Fin d, x = φ t
  · rcases hx with ⟨t, rfl⟩
    rw [hpow_img, stdCycle_pow_self]
    rfl
  · push Not at hx
    rw [hpow_fix d x hx]
    rfl

/- Case 1: m even, s = 1 via Fin.rev -/

/-- Reversal involution i ↦ n - 1 - i on Fin n. -/
def finRevPerm (n : ℕ) : Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

lemma finRevPerm_apply_val (n : ℕ) (i : Fin n) : (finRevPerm n i).val = n - 1 - i.val := rfl

lemma finRevPerm_mul_self (n : ℕ) : finRevPerm n * finRevPerm n = 1 := by
  ext i
  rw [Perm.mul_apply, Perm.one_apply, finRevPerm_apply_val, finRevPerm_apply_val]
  omega

lemma finRevPerm_conj_stdCycle (n : ℕ) :
    finRevPerm n * stdCycle n * (finRevPerm n)⁻¹ = (stdCycle n)⁻¹ := by
  have hinv : (finRevPerm n)⁻¹ = finRevPerm n :=
    inv_eq_of_mul_eq_one_right (finRevPerm_mul_self n)
  rw [hinv]
  apply eq_inv_of_mul_eq_one_left
  ext i
  rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.one_apply,
    finRevPerm_apply_val, stdCycle_apply_val, finRevPerm_apply_val, stdCycle_apply_val]
  have hi : i.val < n := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self, Nat.sub_zero]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, Nat.mod_self, Nat.sub_zero]
    omega
  · have hlt1 : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hlt2 : n - 1 - (i.val + 1) + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega

lemma swapProd_finRev (m : ℕ) (k : ℕ) (hk : k ≤ m) (x : Fin (2 * m + 1)) :
    swapProd (fun j => ⟨min j (2 * m), by omega⟩)
      (fun j => ⟨2 * m - min j (2 * m), by omega⟩) k x =
    if x.val < k ∨ 2 * m - k < x.val then finRevPerm (2 * m + 1) x else x := by
  induction k generalizing x with
  | zero =>
    simp [swapProd]
    omega
  | succ k ih =>
    rw [swapProd, Perm.mul_apply, ih (by omega)]
    have hk' : k < m := by omega
    have hmin : min k (2 * m) = k := Nat.min_eq_left (by omega)
    by_cases hx1 : x = ⟨min k (2 * m), by omega⟩
    · subst hx1
      rw [swap_apply_left]
      ext
      simp only [apply_ite Fin.val, finRevPerm_apply_val, hmin]
      split_ifs <;> omega
    · by_cases hx2 : x = ⟨2 * m - min k (2 * m), by omega⟩
      · subst hx2
        rw [swap_apply_right]
        ext
        simp only [apply_ite Fin.val, finRevPerm_apply_val, hmin]
        split_ifs <;> omega
      · rw [swap_apply_of_ne_of_ne hx1 hx2]
        have hxv1 : x.val ≠ k := fun h => hx1 (by ext; simp [hmin, h])
        have hxv2 : x.val ≠ 2 * m - k := fun h => hx2 (by ext; simp [hmin, h])
        have hiff : (x.val < k ∨ 2 * m - k < x.val) ↔ (x.val < k + 1 ∨ 2 * m - (k + 1) < x.val) := by
          omega
        simp [hiff]

lemma sign_finRevPerm_odd (m : ℕ) : Perm.sign (finRevPerm (2 * m + 1)) = (-1 : ℤˣ) ^ m := by
  have heq : finRevPerm (2 * m + 1) =
      swapProd (fun j => ⟨min j (2 * m), by omega⟩)
        (fun j => ⟨2 * m - min j (2 * m), by omega⟩) m := by
    ext x
    rw [swapProd_finRev m m le_rfl x]
    split_ifs
    · rfl
    · simp [finRevPerm]; omega
  rw [heq]
  apply sign_swapProd
  intro j hj hcontra
  have := congrArg Fin.val hcontra
  simp at this
  omega

theorem rep_oddCycle_even_pos (m : ℕ) (hm : Even m) :
    HasCoprimeCommRep 1 (stdCycle (2 * m + 1)) := by
  refine ⟨finRevPerm (2 * m + 1), (stdCycle (2 * m + 1)) ^ m, ?_, ?_, ?_, ?_⟩
  · have hconj : finRevPerm (2 * m + 1) * (stdCycle (2 * m + 1)) ^ m *
        (finRevPerm (2 * m + 1))⁻¹ = ((stdCycle (2 * m + 1))⁻¹) ^ m := by
      have := congrArg (· ^ m) (finRevPerm_conj_stdCycle (2 * m + 1))
      simpa [conj_pow] using this
    rw [commutatorElement_def]
    calc
      stdCycle (2 * m + 1)
          = (stdCycle (2 * m + 1) ^ (2 * m))⁻¹ := by
              apply eq_inv_of_mul_eq_one_right
              rw [← pow_succ, stdCycle_pow_self]
      _ = ((stdCycle (2 * m + 1))⁻¹) ^ m * ((stdCycle (2 * m + 1)) ^ m)⁻¹ := by
              rw [inv_pow, ← mul_inv_rev, ← pow_add, two_mul]
      _ = finRevPerm (2 * m + 1) * (stdCycle (2 * m + 1)) ^ m *
            (finRevPerm (2 * m + 1))⁻¹ * ((stdCycle (2 * m + 1)) ^ m)⁻¹ := by
              rw [hconj]
  · rw [sign_finRevPerm_odd, hm.neg_one_pow]
  · exact pow_four_eq_one_of_mul_self (finRevPerm_mul_self (2 * m + 1))
  · apply odd_orderOf_of_pow_eq_one (d := 2 * m + 1) ⟨m, rfl⟩
    rw [← pow_mul, mul_comm m (2 * m + 1), pow_mul, stdCycle_pow_self, one_pow]

/- Case 2: Shumyatsky oddInv and oddY for m ≥ 3 (built over pure ℕ functions) -/

def oddInvFun (m x : ℕ) : ℕ :=
  if x = 2 * m then 2 * m - 1
  else if x = 2 * m - 1 then 2 * m
  else 2 * m - 2 - x

lemma oddInvFun_lt (m x : ℕ) (hm : 2 ≤ m) (hx : x < 2 * m + 1) :
    oddInvFun m x < 2 * m + 1 := by
  dsimp [oddInvFun]; split_ifs <;> omega

lemma oddInvFun_invol (m x : ℕ) (hm : 2 ≤ m) (hx : x < 2 * m + 1) :
    oddInvFun m (oddInvFun m x) = x := by
  dsimp [oddInvFun]; split_ifs <;> omega

/-- Involution (2m-1, 2m) * ∏_{t < m-1} (t, 2m-2-t) on Fin (2*m+1) (fixed point m-1). -/
def oddInv (m : ℕ) (hm : 2 ≤ m) : Perm (Fin (2 * m + 1)) where
  toFun i := ⟨oddInvFun m i.val, oddInvFun_lt m i.val hm i.isLt⟩
  invFun i := ⟨oddInvFun m i.val, oddInvFun_lt m i.val hm i.isLt⟩
  left_inv i := by ext; exact oddInvFun_invol m i.val hm i.isLt
  right_inv i := by ext; exact oddInvFun_invol m i.val hm i.isLt

lemma oddInv_apply_val (m : ℕ) (hm : 2 ≤ m) (i : Fin (2 * m + 1)) :
    (oddInv m hm i).val = oddInvFun m i.val := rfl

lemma oddInv_mul_self (m : ℕ) (hm : 2 ≤ m) : oddInv m hm * oddInv m hm = 1 := by
  ext i
  rw [Perm.mul_apply, Perm.one_apply, oddInv_apply_val, oddInv_apply_val]
  exact oddInvFun_invol m i.val hm i.isLt

lemma oddInv_apply_apply (m : ℕ) (hm : 2 ≤ m) (x : Fin (2 * m + 1)) :
    oddInv m hm (oddInv m hm x) = x := by
  ext; exact oddInvFun_invol m x.val hm x.isLt

lemma oddInv_pow_four (m : ℕ) (hm : 2 ≤ m) : oddInv m hm ^ 4 = 1 :=
  pow_four_eq_one_of_mul_self (oddInv_mul_self m hm)

lemma swapProd_oddInv (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1) (x : Fin (2 * m + 1)) :
    swapProd (fun j => ⟨min j (2 * m - 2), by omega⟩)
      (fun j => ⟨2 * m - 2 - min j (2 * m - 2), by omega⟩) k x =
    if x.val < k ∨ (2 * m - 2 - k < x.val ∧ x.val ≤ 2 * m - 2) then oddInv m hm x else x := by
  induction k generalizing x with
  | zero =>
    simp [swapProd]
  | succ k ih =>
    rw [swapProd, Perm.mul_apply, ih (by omega)]
    have hk' : k < m - 1 := by omega
    have hmin : min k (2 * m - 2) = k := Nat.min_eq_left (by omega)
    by_cases hx1 : x = ⟨min k (2 * m - 2), by omega⟩
    · subst hx1
      rw [swap_apply_left]
      ext
      simp only [apply_ite Fin.val, oddInv_apply_val, hmin, oddInvFun]
      split_ifs <;> omega
    · by_cases hx2 : x = ⟨2 * m - 2 - min k (2 * m - 2), by omega⟩
      · subst hx2
        rw [swap_apply_right]
        ext
        simp only [apply_ite Fin.val, oddInv_apply_val, hmin, oddInvFun]
        split_ifs <;> omega
      · rw [swap_apply_of_ne_of_ne hx1 hx2]
        have hxv1 : x.val ≠ k := fun h => hx1 (by ext; simp [hmin, h])
        have hxv2 : x.val ≠ 2 * m - 2 - k := fun h => hx2 (by ext; simp [hmin, h])
        have hiff : (x.val < k ∨ (2 * m - 2 - k < x.val ∧ x.val ≤ 2 * m - 2)) ↔
            (x.val < k + 1 ∨ (2 * m - 2 - (k + 1) < x.val ∧ x.val ≤ 2 * m - 2)) := by omega
        simp [hiff]

lemma sign_oddInv (m : ℕ) (hm : 2 ≤ m) : Perm.sign (oddInv m hm) = (-1 : ℤˣ) ^ m := by
  have heq : oddInv m hm =
      swapProd (fun j => ⟨min j (2 * m - 2), by omega⟩)
        (fun j => ⟨2 * m - 2 - min j (2 * m - 2), by omega⟩) (m - 1) *
      swap (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)) ⟨2 * m, by omega⟩ := by
    ext x
    rw [Perm.mul_apply, swapProd_oddInv m hm (m - 1) le_rfl]
    by_cases h1 : x = ⟨2 * m - 1, by omega⟩
    · subst h1
      rw [swap_apply_left, apply_ite Fin.val, oddInv_apply_val]
      dsimp [oddInvFun]; split_ifs <;> omega
    · by_cases h2 : x = ⟨2 * m, by omega⟩
      · subst h2
        rw [swap_apply_right, apply_ite Fin.val, oddInv_apply_val]
        dsimp [oddInvFun]; split_ifs <;> omega
      · rw [swap_apply_of_ne_of_ne h1 h2, apply_ite Fin.val, oddInv_apply_val]
        have hxv1 : x.val ≠ 2 * m - 1 := fun h => h1 (by ext; exact h)
        have hxv2 : x.val ≠ 2 * m := fun h => h2 (by ext; exact h)
        dsimp [oddInvFun]; split_ifs <;> omega
  rw [heq, map_mul, sign_swapProd, Perm.sign_swap]
  · rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro j hj h; have := congrArg Fin.val h; simp at this; omega

def oddYFun (m x : ℕ) : ℕ :=
  if x = 2 * m then m - 1
  else if x = m - 1 then 2 * m - 1
  else if x = 2 * m - 1 then m - 2
  else if x = 0 then 2 * m
  else if x ≤ m - 2 then x - 1
  else x

def oddYInvFun (m x : ℕ) : ℕ :=
  if x = m - 1 then 2 * m
  else if x = 2 * m - 1 then m - 1
  else if x = m - 2 then 2 * m - 1
  else if x = 2 * m then 0
  else if x < m - 2 then x + 1
  else x

lemma oddYFun_lt (m x : ℕ) (hm : 3 ≤ m) (hx : x < 2 * m + 1) :
    oddYFun m x < 2 * m + 1 := by
  dsimp [oddYFun]; split_ifs <;> omega

lemma oddYInvFun_lt (m x : ℕ) (hm : 3 ≤ m) (hx : x < 2 * m + 1) :
    oddYInvFun m x < 2 * m + 1 := by
  dsimp [oddYInvFun]; split_ifs <;> omega

lemma oddYInvFun_oddYFun (m x : ℕ) (hm : 3 ≤ m) (hx : x < 2 * m + 1) :
    oddYInvFun m (oddYFun m x) = x := by
  have hy : oddYFun m x =
      if x = 2 * m then m - 1
      else if x = m - 1 then 2 * m - 1
      else if x = 2 * m - 1 then m - 2
      else if x = 0 then 2 * m
      else if x ≤ m - 2 then x - 1
      else x := rfl
  rw [hy]
  split_ifs <;> dsimp [oddYInvFun] <;> split_ifs <;> omega

lemma oddYFun_oddYInvFun (m x : ℕ) (hm : 3 ≤ m) (hx : x < 2 * m + 1) :
    oddYFun m (oddYInvFun m x) = x := by
  have hy : oddYInvFun m x =
      if x = m - 1 then 2 * m
      else if x = 2 * m - 1 then m - 1
      else if x = m - 2 then 2 * m - 1
      else if x = 2 * m then 0
      else if x < m - 2 then x + 1
      else x := rfl
  rw [hy]
  split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega

/-- Shumyatsky (m + 2)-cycle y₁ = (2m, m-1, 2m-1, m-2, ..., 1, 0) on Fin (2*m+1). -/
def oddY (m : ℕ) (hm : 3 ≤ m) : Perm (Fin (2 * m + 1)) where
  toFun i := ⟨oddYFun m i.val, oddYFun_lt m i.val hm i.isLt⟩
  invFun i := ⟨oddYInvFun m i.val, oddYInvFun_lt m i.val hm i.isLt⟩
  left_inv i := by ext; exact oddYInvFun_oddYFun m i.val hm i.isLt
  right_inv i := by ext; exact oddYFun_oddYInvFun m i.val hm i.isLt

lemma oddY_apply_val (m : ℕ) (hm : 3 ≤ m) (i : Fin (2 * m + 1)) :
    (oddY m hm i).val = oddYFun m i.val := rfl

lemma oddY_symm_apply_val (m : ℕ) (hm : 3 ≤ m) (i : Fin (2 * m + 1)) :
    ((oddY m hm).symm i).val = oddYInvFun m i.val := rfl

def oddYPhiFun (m r : ℕ) : ℕ :=
  if r = 0 then 2 * m
  else if r = 1 then m - 1
  else if r = 2 then 2 * m - 1
  else m + 1 - r

lemma oddYPhiFun_lt (m r : ℕ) (hm : 3 ≤ m) (hr : r < m + 2) :
    oddYPhiFun m r < 2 * m + 1 := by
  dsimp [oddYPhiFun]; split_ifs <;> omega

lemma oddYFun_oddYPhiFun (m r : ℕ) (hm : 3 ≤ m) (hr : r < m + 2) :
    oddYFun m (oddYPhiFun m r) = oddYPhiFun m ((r + 1) % (m + 2)) := by
  by_cases h0 : r = 0
  · subst h0
    have hmod : (0 + 1) % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; dsimp [oddYFun, oddYPhiFun]; split_ifs <;> omega
  · by_cases h1 : r = 1
    · subst h1
      have hmod : (1 + 1) % (m + 2) = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; dsimp [oddYFun, oddYPhiFun]; split_ifs <;> omega
    · by_cases h2 : r = 2
      · subst h2
        have hmod : (2 + 1) % (m + 2) = 3 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; dsimp [oddYFun, oddYPhiFun]; split_ifs <;> omega
      · by_cases hlast : r = m + 1
        · subst hlast
          have hmod : (m + 1 + 1) % (m + 2) = 0 := Nat.mod_self (m + 2)
          rw [hmod]; dsimp [oddYFun, oddYPhiFun]; split_ifs <;> omega
        · have hmod : (r + 1) % (m + 2) = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; dsimp [oddYFun, oddYPhiFun]
          simp only [h0, h1, h2, ↓reduceIte]
          split_ifs <;> omega

lemma oddY_pow_eq_one (m : ℕ) (hm : 3 ≤ m) : oddY m hm ^ (m + 2) = 1 := by
  let φ : Fin (m + 2) → Fin (2 * m + 1) :=
    fun r => ⟨oddYPhiFun m r.val, oddYPhiFun_lt m r.val hm r.isLt⟩
  apply pow_eq_one_of_cycle_embed (oddY m hm) φ
  · intro r
    ext
    rw [oddY_apply_val]
    change oddYFun m (oddYPhiFun m r.val) = oddYPhiFun m (stdCycle (m + 2) r).val
    rw [stdCycle_apply_val]
    exact oddYFun_oddYPhiFun m r.val hm r.isLt
  · intro x hx
    ext
    rw [oddY_apply_val]
    unfold oddYFun
    split_ifs with h1 h2 h3 h4 h5
    · exfalso; exact hx ⟨0, by omega⟩ (by ext; dsimp [φ, oddYPhiFun]; exact h1)
    · exfalso; exact hx ⟨1, by omega⟩ (by ext; dsimp [φ, oddYPhiFun]; exact h2)
    · exfalso; exact hx ⟨2, by omega⟩ (by ext; dsimp [φ, oddYPhiFun]; exact h3)
    · exfalso; exact hx ⟨m + 1, by omega⟩ (by ext; dsimp [φ, oddYPhiFun]; split_ifs <;> omega)
    · exfalso; exact hx ⟨m + 1 - x.val, by omega⟩ (by ext; dsimp [φ, oddYPhiFun]; split_ifs <;> omega)
    · rfl

lemma comm_oddInv_oddY_nat (m x : ℕ) (hm : 3 ≤ m) (hx : x < 2 * m + 1) :
    oddInvFun m (oddYFun m (oddInvFun m (oddYInvFun m x))) = (x + 1) % (2 * m + 1) := by
  by_cases h1 : x = m - 1
  · subst h1
    have h1' : oddYInvFun m (m - 1) = 2 * m := by dsimp [oddYInvFun]; split_ifs <;> omega
    have h2' : oddInvFun m (2 * m) = 2 * m - 1 := by dsimp [oddInvFun]; split_ifs <;> omega
    have h3' : oddYFun m (2 * m - 1) = m - 2 := by dsimp [oddYFun]; split_ifs <;> omega
    have h4' : oddInvFun m (m - 2) = m := by dsimp [oddInvFun]; split_ifs <;> omega
    rw [h1', h2', h3', h4', Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases h2 : x = 2 * m - 1
    · subst h2
      have h1' : oddYInvFun m (2 * m - 1) = m - 1 := by dsimp [oddYInvFun]; split_ifs <;> omega
      have h2' : oddInvFun m (m - 1) = m - 1 := by dsimp [oddInvFun]; split_ifs <;> omega
      have h3' : oddYFun m (m - 1) = 2 * m - 1 := by dsimp [oddYFun]; split_ifs <;> omega
      have h4' : oddInvFun m (2 * m - 1) = 2 * m := by dsimp [oddInvFun]; split_ifs <;> omega
      rw [h1', h2', h3', h4', Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h3 : x = m - 2
      · subst h3
        have h1' : oddYInvFun m (m - 2) = 2 * m - 1 := by dsimp [oddYInvFun]; split_ifs <;> omega
        have h2' : oddInvFun m (2 * m - 1) = 2 * m := by dsimp [oddInvFun]; split_ifs <;> omega
        have h3' : oddYFun m (2 * m) = m - 1 := by dsimp [oddYFun]; split_ifs <;> omega
        have h4' : oddInvFun m (m - 1) = m - 1 := by dsimp [oddInvFun]; split_ifs <;> omega
        rw [h1', h2', h3', h4', Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases h4 : x = 2 * m
        · subst h4
          have h1' : oddYInvFun m (2 * m) = 0 := by dsimp [oddYInvFun]; split_ifs <;> omega
          have h2' : oddInvFun m 0 = 2 * m - 2 := by dsimp [oddInvFun]; split_ifs <;> omega
          have h3' : oddYFun m (2 * m - 2) = 2 * m - 2 := by dsimp [oddYFun]; split_ifs <;> omega
          have h4' : oddInvFun m (2 * m - 2) = 0 := by dsimp [oddInvFun]; split_ifs <;> omega
          rw [h1', h2', h3', h4', Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]
          by_cases h5 : x < m - 2
          · have h1' : oddYInvFun m x = x + 1 := by dsimp [oddYInvFun]; split_ifs <;> omega
            have h2' : oddInvFun m (x + 1) = 2 * m - 2 - (x + 1) := by dsimp [oddInvFun]; split_ifs <;> omega
            have h3' : oddYFun m (2 * m - 2 - (x + 1)) = 2 * m - 2 - (x + 1) := by dsimp [oddYFun]; split_ifs <;> omega
            have h4' : oddInvFun m (2 * m - 2 - (x + 1)) = x + 1 := by dsimp [oddInvFun]; split_ifs <;> omega
            rw [h1', h2', h3', h4']
          · by_cases h6 : x = 2 * m - 2
            · subst h6
              have h1' : oddYInvFun m (2 * m - 2) = 2 * m - 2 := by dsimp [oddYInvFun]; split_ifs <;> omega
              have h2' : oddInvFun m (2 * m - 2) = 0 := by dsimp [oddInvFun]; split_ifs <;> omega
              have h3' : oddYFun m 0 = 2 * m := by dsimp [oddYFun]; split_ifs <;> omega
              have h4' : oddInvFun m (2 * m) = 2 * m - 1 := by dsimp [oddInvFun]; split_ifs <;> omega
              rw [h1', h2', h3', h4']; omega
            · have h1' : oddYInvFun m x = x := by dsimp [oddYInvFun]; split_ifs <;> omega
              have h2' : oddInvFun m x = 2 * m - 2 - x := by dsimp [oddInvFun]; split_ifs <;> omega
              have h3' : oddYFun m (2 * m - 2 - x) = 2 * m - 2 - x - 1 := by dsimp [oddYFun]; split_ifs <;> omega
              have h4' : oddInvFun m (2 * m - 2 - x - 1) = x + 1 := by dsimp [oddInvFun]; split_ifs <;> omega
              rw [h1', h2', h3', h4']

lemma comm_oddInv_oddY (m : ℕ) (hm : 3 ≤ m) :
    ⁅oddInv m (by omega), oddY m hm⁆ = stdCycle (2 * m + 1) := by
  have hinv : (oddInv m (by omega))⁻¹ = oddInv m (by omega) :=
    inv_eq_of_mul_eq_one_right (oddInv_mul_self m (by omega))
  rw [commutatorElement_def, hinv]
  ext x
  simp only [Perm.mul_apply, Perm.inv_def]
  rw [oddInv_apply_val, oddY_apply_val, oddInv_apply_val, oddY_symm_apply_val, stdCycle_apply_val]
  exact comm_oddInv_oddY_nat m x.val hm x.isLt

lemma rep_oddCycle_odd_neg (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) :
    HasCoprimeCommRep (-1) (stdCycle (2 * m + 1)) := by
  refine ⟨oddInv m (by omega), oddY m hm, (comm_oddInv_oddY m hm).symm, ?_,
    oddInv_pow_four m (by omega), ?_⟩
  · rw [sign_oddInv, hodd.neg_one_pow]
  · apply odd_orderOf_of_pow_eq_one _ (oddY_pow_eq_one m hm)
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩

lemma rep_oddCycle_odd_pos (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) :
    HasCoprimeCommRep 1 (stdCycle (2 * m + 1)) := by
  have hflip := HasCoprimeCommRep.flipSign_of_two_swaps
    (g := stdCycle (2 * m + 1)) (a := oddInv m (by omega)) (y := oddY m hm)
    (s := -1)
    (comm_oddInv_oddY m hm).symm
    (by rw [sign_oddInv, hodd.neg_one_pow])
    (oddInv_pow_four m (by omega))
    (by
      apply odd_orderOf_of_pow_eq_one _ (oddY_pow_eq_one m hm)
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k + 1, by omega⟩)
    (u := ⟨m, by omega⟩) (v := ⟨m + 1, by omega⟩)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (by ext; rw [oddY_apply_val]; dsimp [oddYFun]; split_ifs <;> omega)
    (by ext; rw [oddY_apply_val]; dsimp [oddYFun]; split_ifs <;> omega)
    (oddInv_apply_apply m (by omega) ⟨m, by omega⟩)
    (oddInv_apply_apply m (by omega) ⟨m + 1, by omega⟩)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
  simpa using hflip

/- Case 3: m ≥ 4 even, s = -1 via oddY * swap 0 (2m - 2) -/

def oddYSwapPhiFun (m r : ℕ) : ℕ :=
  if r = 0 then 2 * m
  else if r = 1 then m - 1
  else if r = 2 then 2 * m - 1
  else if r = m + 2 then 2 * m - 2
  else m + 1 - r

lemma oddYSwapPhiFun_lt (m r : ℕ) (hm : 4 ≤ m) (hr : r < m + 3) :
    oddYSwapPhiFun m r < 2 * m + 1 := by
  dsimp [oddYSwapPhiFun]; split_ifs <;> omega

lemma oddY_mul_swap_step_nat (m r : ℕ) (hm : 4 ≤ m) (hr : r < m + 3) :
    oddYFun m (if oddYSwapPhiFun m r = 0 then 2 * m - 2
      else if oddYSwapPhiFun m r = 2 * m - 2 then 0 else oddYSwapPhiFun m r) =
    oddYSwapPhiFun m ((r + 1) % (m + 3)) := by
  by_cases hr0 : r = 0
  · subst hr0
    have h1 : oddYSwapPhiFun m 0 = 2 * m := rfl
    have hmod : (0 + 1) % (m + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, hmod]; dsimp [oddYSwapPhiFun]; split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega
  · by_cases hr1 : r = 1
    · subst hr1
      have h1 : oddYSwapPhiFun m 1 = m - 1 := rfl
      have hmod : (1 + 1) % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
      rw [h1, hmod]; dsimp [oddYSwapPhiFun]; split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega
    · by_cases hr2 : r = 2
      · subst hr2
        have h1 : oddYSwapPhiFun m 2 = 2 * m - 1 := rfl
        have hmod : (2 + 1) % (m + 3) = 3 := Nat.mod_eq_of_lt (by omega)
        rw [h1, hmod]; dsimp [oddYSwapPhiFun]; split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega
      · by_cases hrm1 : r = m + 1
        · subst hrm1
          have h1 : oddYSwapPhiFun m (m + 1) = 0 := by dsimp [oddYSwapPhiFun]; split_ifs <;> omega
          have hmod : (m + 1 + 1) % (m + 3) = m + 2 := Nat.mod_eq_of_lt (by omega)
          rw [h1, hmod]; dsimp [oddYSwapPhiFun]; split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega
        · by_cases hrm2 : r = m + 2
          · subst hrm2
            have h1 : oddYSwapPhiFun m (m + 2) = 2 * m - 2 := by dsimp [oddYSwapPhiFun]; split_ifs <;> omega
            have hmod : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
            rw [h1, hmod]; dsimp [oddYSwapPhiFun]; split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega
          · have h1 : oddYSwapPhiFun m r = m + 1 - r := by
              dsimp [oddYSwapPhiFun]; simp only [hr0, hr1, hr2, hrm2, ↓reduceIte]
            have hmod : (r + 1) % (m + 3) = r + 1 := Nat.mod_eq_of_lt (by omega)
            have h2 : oddYSwapPhiFun m (r + 1) = m + 1 - (r + 1) := by
              dsimp [oddYSwapPhiFun]; split_ifs <;> omega
            rw [h1, hmod, h2]; split_ifs <;> dsimp [oddYFun] <;> split_ifs <;> omega

lemma oddY_mul_swap_pow_eq_one (m : ℕ) (hm : 4 ≤ m) :
    (oddY m (by omega) * swap (0 : Fin (2 * m + 1)) ⟨2 * m - 2, by omega⟩) ^ (m + 3) = 1 := by
  let y := oddY m (by omega) * swap (0 : Fin (2 * m + 1)) ⟨2 * m - 2, by omega⟩
  let φ : Fin (m + 3) → Fin (2 * m + 1) :=
    fun r => ⟨oddYSwapPhiFun m r.val, oddYSwapPhiFun_lt m r.val hm r.isLt⟩
  apply pow_eq_one_of_cycle_embed y φ
  · intro r
    ext
    dsimp [y]
    rw [oddY_apply_val]
    have hsw : ∀ x : Fin (2 * m + 1),
        ((swap (0 : Fin (2 * m + 1)) ⟨2 * m - 2, by omega⟩) x).val =
          if x.val = 0 then 2 * m - 2
          else if x.val = 2 * m - 2 then 0
          else x.val := by
      intro x
      by_cases h0 : x = 0
      · subst h0; simp [swap_apply_left]
      · by_cases h2 : x = ⟨2 * m - 2, by omega⟩
        · subst h2; rw [swap_apply_right]; simp only [Fin.val_zero]; split_ifs <;> omega
        · rw [swap_apply_of_ne_of_ne h0 h2]
          have hxv0 : x.val ≠ 0 := fun h => h0 (by ext; exact h)
          have hxv2 : x.val ≠ 2 * m - 2 := fun h => h2 (by ext; exact h)
          simp [hxv0, hxv2]
    rw [hsw]
    change oddYFun m (if oddYSwapPhiFun m r.val = 0 then 2 * m - 2
      else if oddYSwapPhiFun m r.val = 2 * m - 2 then 0 else oddYSwapPhiFun m r.val) =
      oddYSwapPhiFun m (stdCycle (m + 3) r).val
    rw [stdCycle_apply_val]
    exact oddY_mul_swap_step_nat m r.val hm r.isLt
  · intro x hx
    dsimp [y]
    have hne0 : x ≠ (0 : Fin (2 * m + 1)) :=
      fun h => hx ⟨m + 1, by omega⟩ (by ext; rw [h]; change (0 : ℕ) = oddYSwapPhiFun m (m + 1); dsimp [oddYSwapPhiFun]; split_ifs <;> omega)
    have hne2m2 : x ≠ ⟨2 * m - 2, by omega⟩ :=
      fun h => hx ⟨m + 2, by omega⟩ (by ext; rw [h]; dsimp [φ, oddYSwapPhiFun]; split_ifs <;> omega)
    rw [swap_apply_of_ne_of_ne hne0 hne2m2]
    ext
    rw [oddY_apply_val]
    unfold oddYFun
    split_ifs with h1 h2 h3 h4 h5
    · exfalso; exact hx ⟨0, by omega⟩ (by ext; dsimp [φ, oddYSwapPhiFun]; exact h1)
    · exfalso; exact hx ⟨1, by omega⟩ (by ext; dsimp [φ, oddYSwapPhiFun]; exact h2)
    · exfalso; exact hx ⟨2, by omega⟩ (by ext; dsimp [φ, oddYSwapPhiFun]; exact h3)
    · exfalso; exact hne0 (by ext; exact h4)
    · exfalso; exact hx ⟨m + 1 - x.val, by omega⟩ (by ext; dsimp [φ, oddYSwapPhiFun]; split_ifs <;> omega)
    · rfl

lemma commute_oddInv_swap0 (m : ℕ) (hm : 4 ≤ m) :
    Commute (oddInv m (by omega))
      (swap (0 : Fin (2 * m + 1)) ⟨2 * m - 2, by omega⟩) := by
  rw [Commute, SemiconjBy]
  ext x
  rw [Perm.mul_apply, Perm.mul_apply]
  have hinv0 : oddInv m (by omega) (0 : Fin (2 * m + 1)) = ⟨2 * m - 2, by omega⟩ := by
    ext; change oddInvFun m 0 = 2 * m - 2; dsimp [oddInvFun]; split_ifs <;> omega
  have hinv2 : oddInv m (by omega) ⟨2 * m - 2, by omega⟩ = (0 : Fin (2 * m + 1)) := by
    ext; change oddInvFun m (2 * m - 2) = 0; dsimp [oddInvFun]; split_ifs <;> omega
  by_cases hx0 : x = (0 : Fin (2 * m + 1))
  · subst hx0; rw [swap_apply_left, hinv0, hinv2, swap_apply_right]
  · by_cases hx2 : x = ⟨2 * m - 2, by omega⟩
    · subst hx2; rw [swap_apply_right, hinv0, hinv2, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne hx0 hx2]
      have hne0' : oddInv m (by omega) x ≠ (0 : Fin (2 * m + 1)) := by
        intro h; apply hx2
        have := congrArg (oddInv m (by omega)) h
        rw [oddInv_apply_apply, hinv0] at this; exact this
      have hne2' : oddInv m (by omega) x ≠ ⟨2 * m - 2, by omega⟩ := by
        intro h; apply hx0
        have := congrArg (oddInv m (by omega)) h
        rw [oddInv_apply_apply, hinv2] at this; exact this
      rw [swap_apply_of_ne_of_ne hne0' hne2']

lemma rep_oddCycle_even_neg (m : ℕ) (hm : 4 ≤ m) (heven : Even m) :
    HasCoprimeCommRep (-1) (stdCycle (2 * m + 1)) := by
  let σ : Perm (Fin (2 * m + 1)) := swap (0 : Fin (2 * m + 1)) ⟨2 * m - 2, by omega⟩
  let y : Perm (Fin (2 * m + 1)) := oddY m (by omega) * σ
  have hcomm : ⁅oddInv m (by omega), y⁆ = stdCycle (2 * m + 1) := by
    have hcomm_eq : ⁅oddInv m (by omega), y⁆ = ⁅oddInv m (by omega), oddY m (by omega)⁆ := by
      dsimp [y]
      rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
      have hswap : σ * (oddInv m (by omega))⁻¹ * σ⁻¹ = (oddInv m (by omega))⁻¹ := by
        have h1 : σ * (oddInv m (by omega))⁻¹ = (oddInv m (by omega))⁻¹ * σ :=
          (commute_oddInv_swap0 m hm).inv_left.symm
        rw [h1, mul_assoc, mul_inv_cancel, mul_one]
      calc oddInv m (by omega) * (oddY m (by omega) * σ) * (oddInv m (by omega))⁻¹ *
            (σ⁻¹ * (oddY m (by omega))⁻¹)
          = oddInv m (by omega) * oddY m (by omega) *
            (σ * (oddInv m (by omega))⁻¹ * σ⁻¹) * (oddY m (by omega))⁻¹ := by group
        _ = oddInv m (by omega) * oddY m (by omega) * (oddInv m (by omega))⁻¹ *
            (oddY m (by omega))⁻¹ := by rw [hswap]
    rw [hcomm_eq, comm_oddInv_oddY]
  have hflip := HasCoprimeCommRep.flipSign_of_two_swaps
    (g := stdCycle (2 * m + 1)) (a := oddInv m (by omega)) (y := y)
    (s := 1)
    hcomm.symm
    (by rw [sign_oddInv, heven.neg_one_pow])
    (oddInv_pow_four m (by omega))
    (by
      apply odd_orderOf_of_pow_eq_one _ (oddY_mul_swap_pow_eq_one m hm)
      rcases heven with ⟨k, rfl⟩
      exact ⟨k + 1, by omega⟩)
    (u := ⟨m, by omega⟩) (v := ⟨m + 1, by omega⟩)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (by
      dsimp [y, σ]
      have hne0 : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m - 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne0 hne2]
      ext; rw [oddY_apply_val]; dsimp [oddYFun]; split_ifs <;> omega)
    (by
      dsimp [y, σ]
      have hne0 : (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      have hne2 : (⟨m + 1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m - 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne0 hne2]
      ext; rw [oddY_apply_val]; dsimp [oddYFun]; split_ifs <;> omega)
    (oddInv_apply_apply m (by omega) ⟨m, by omega⟩)
    (oddInv_apply_apply m (by omega) ⟨m + 1, by omega⟩)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
    (by intro h; have := congrArg Fin.val h; rw [oddInv_apply_val] at this; dsimp [oddInvFun] at this; split_ifs at this <;> omega)
  simpa using hflip

/-- Main theorem for all odd cycles of length ≥ 5. -/
theorem rep_oddCycle (m : ℕ) (hm : 2 ≤ m) (s : ℤˣ) :
    HasCoprimeCommRep s (stdCycle (2 * m + 1)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rcases Nat.even_or_odd m with heven | hodd
    · exact rep_oddCycle_even_pos m heven
    · exact rep_oddCycle_odd_pos m (by
        rcases hodd with ⟨k, rfl⟩; omega) hodd
  · rcases Nat.even_or_odd m with heven | hodd
    · by_cases hm2 : m = 2
      · subst hm2; exact rep_cycle5_neg
      · exact rep_oddCycle_even_neg m (by
          rcases heven with ⟨k, rfl⟩; omega) heven
    · exact rep_oddCycle_odd_neg m (by
        rcases hodd with ⟨k, rfl⟩; omega) hodd

end ShumyatskyAlt

