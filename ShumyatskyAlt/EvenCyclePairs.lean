module

public import ShumyatskyAlt.OddCycles

/-!
# Even-cycle-pair commutator representations

Proves rep_evenPair: every disjoint pair of even cycles
Perm.sumCongr (stdCycle (2 * i)) (stdCycle (2 * j)) with 1 ≤ i ≤ j admits a
HasCoprimeCommRep s for s = 1, and also for s = -1 whenever (i, j) ≠ (1, 1).
-/

open scoped commutatorElement
open Equiv

@[expose] public section

namespace ShumyatskyAlt

/- Standard even pair on Fin (2 * i + 2 * j) -/

def stdEvenPairFun (i j x : ℕ) : ℕ :=
  if x < 2 * i then (x + 1) % (2 * i)
  else 2 * i + (x - 2 * i + 1) % (2 * j)

def stdEvenPairInvFun (i j x : ℕ) : ℕ :=
  if x < 2 * i then if x = 0 then 2 * i - 1 else x - 1
  else if x = 2 * i then 2 * i + 2 * j - 1 else x - 1

lemma stdEvenPairFun_lt (i j x : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (_hx : x < 2 * i + 2 * j) :
    stdEvenPairFun i j x < 2 * i + 2 * j := by
  dsimp [stdEvenPairFun]
  split_ifs with h
  · have := Nat.mod_lt (x + 1) (by omega : 0 < 2 * i); omega
  · have := Nat.mod_lt (x - 2 * i + 1) (by omega : 0 < 2 * j); omega

lemma stdEvenPairInvFun_lt (i j x : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hx : x < 2 * i + 2 * j) :
    stdEvenPairInvFun i j x < 2 * i + 2 * j := by
  dsimp [stdEvenPairInvFun]; split_ifs <;> omega

lemma stdEvenPairInvFun_stdEvenPairFun (i j x : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hx : x < 2 * i + 2 * j) :
    stdEvenPairInvFun i j (stdEvenPairFun i j x) = x := by
  by_cases h : x < 2 * i
  · have hf : stdEvenPairFun i j x = (x + 1) % (2 * i) := by
      dsimp [stdEvenPairFun]; simp only [h, ↓reduceIte]
    rw [hf]
    by_cases hlast : x + 1 = 2 * i
    · rw [hlast, Nat.mod_self]; dsimp [stdEvenPairInvFun]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [stdEvenPairInvFun]; split_ifs <;> omega
  · have hf : stdEvenPairFun i j x = 2 * i + (x - 2 * i + 1) % (2 * j) := by
      dsimp [stdEvenPairFun]; simp only [h, ↓reduceIte]
    rw [hf]
    by_cases hlast : x - 2 * i + 1 = 2 * j
    · rw [hlast, Nat.mod_self, Nat.add_zero]; dsimp [stdEvenPairInvFun]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [stdEvenPairInvFun]; split_ifs <;> omega

lemma stdEvenPairFun_stdEvenPairInvFun (i j x : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hx : x < 2 * i + 2 * j) :
    stdEvenPairFun i j (stdEvenPairInvFun i j x) = x := by
  by_cases h1 : x < 2 * i
  · by_cases h2 : x = 0
    · subst h2
      have hf : stdEvenPairInvFun i j 0 = 2 * i - 1 := by
        dsimp [stdEvenPairInvFun]; split_ifs <;> omega
      rw [hf]; dsimp [stdEvenPairFun]
      have hlt : 2 * i - 1 < 2 * i := by omega
      simp only [hlt, ↓reduceIte]
      have heq : 2 * i - 1 + 1 = 2 * i := by omega
      rw [heq, Nat.mod_self]
    · have hf : stdEvenPairInvFun i j x = x - 1 := by
        dsimp [stdEvenPairInvFun]; split_ifs <;> omega
      rw [hf]; dsimp [stdEvenPairFun]
      have hlt : x - 1 < 2 * i := by omega
      simp only [hlt, ↓reduceIte]
      have heq : x - 1 + 1 = x := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  · by_cases h2 : x = 2 * i
    · subst h2
      have hf : stdEvenPairInvFun i j (2 * i) = 2 * i + 2 * j - 1 := by
        dsimp [stdEvenPairInvFun]; split_ifs <;> omega
      rw [hf]; dsimp [stdEvenPairFun]
      have hnot : ¬(2 * i + 2 * j - 1 < 2 * i) := by omega
      simp only [hnot, ↓reduceIte]
      have heq : 2 * i + 2 * j - 1 - 2 * i + 1 = 2 * j := by omega
      rw [heq, Nat.mod_self, Nat.add_zero]
    · have hf : stdEvenPairInvFun i j x = x - 1 := by
        dsimp [stdEvenPairInvFun]; split_ifs <;> omega
      rw [hf]; dsimp [stdEvenPairFun]
      have hnot : ¬(x - 1 < 2 * i) := by omega
      simp only [hnot, ↓reduceIte]
      have heq : x - 1 - 2 * i + 1 = x - 2 * i := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]; omega

/-- Disjoint product of a (2*i)-cycle on [0, 2*i) and a (2*j)-cycle on [2*i, 2*i+2*j). -/
def stdEvenPair (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) : Perm (Fin (2 * i + 2 * j)) where
  toFun x := ⟨stdEvenPairFun i j x.val, stdEvenPairFun_lt i j x.val hi hj x.isLt⟩
  invFun x := ⟨stdEvenPairInvFun i j x.val, stdEvenPairInvFun_lt i j x.val hi hj x.isLt⟩
  left_inv x := by ext; exact stdEvenPairInvFun_stdEvenPairFun i j x.val hi hj x.isLt
  right_inv x := by ext; exact stdEvenPairFun_stdEvenPairInvFun i j x.val hi hj x.isLt

lemma stdEvenPair_apply_val (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (x : Fin (2 * i + 2 * j)) :
    (stdEvenPair i j hi hj x).val = stdEvenPairFun i j x.val := rfl

lemma stdEvenPair_eq_conj_sumCongr (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Perm.sumCongr (stdCycle (2 * i)) (stdCycle (2 * j)) =
      Equiv.permCongr finSumFinEquiv.symm (stdEvenPair i j hi hj) := by
  ext s
  rcases s with a | b
  · simp only [Perm.sumCongr_apply, Sum.map_inl, Equiv.permCongr_apply, Equiv.symm_symm]
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    ext
    simp only [Fin.val_castAdd, stdEvenPair_apply_val, stdCycle_apply_val, stdEvenPairFun]
    simp only [a.isLt, ↓reduceIte]
  · simp only [Perm.sumCongr_apply, Sum.map_inr, Equiv.permCongr_apply, Equiv.symm_symm]
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    ext
    simp only [Fin.val_natAdd, stdEvenPair_apply_val, stdCycle_apply_val, stdEvenPairFun]
    have hnot : ¬(2 * i + b.val < 2 * i) := by omega
    simp only [hnot, ↓reduceIte]
    simp

/- Sign of finRevPerm (2 * k) -/

lemma swapProd_finRev_even (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : m ≤ k) (x : Fin (2 * k)) :
    swapProd (fun j => ⟨min j (2 * k - 1), by omega⟩)
      (fun j => ⟨2 * k - 1 - min j (2 * k - 1), by omega⟩) m x =
    if x.val < m ∨ 2 * k - 1 - m < x.val then finRevPerm (2 * k) x else x := by
  induction m generalizing x with
  | zero =>
    simp [swapProd]; omega
  | succ m ih =>
    rw [swapProd, Perm.mul_apply, ih (by omega)]
    have hm' : m < k := by omega
    have hmin : min m (2 * k - 1) = m := Nat.min_eq_left (by omega)
    by_cases hx1 : x = ⟨min m (2 * k - 1), by omega⟩
    · subst hx1
      rw [swap_apply_left]
      ext
      simp only [apply_ite Fin.val, finRevPerm_apply_val, hmin]
      split_ifs <;> omega
    · by_cases hx2 : x = ⟨2 * k - 1 - min m (2 * k - 1), by omega⟩
      · subst hx2
        rw [swap_apply_right]
        ext
        simp only [apply_ite Fin.val, finRevPerm_apply_val, hmin]
        split_ifs <;> omega
      · rw [swap_apply_of_ne_of_ne hx1 hx2]
        have hxv1 : x.val ≠ m := fun h => hx1 (by ext; simp [hmin, h])
        have hxv2 : x.val ≠ 2 * k - 1 - m := fun h => hx2 (by ext; simp [hmin, h])
        have hiff : (x.val < m ∨ 2 * k - 1 - m < x.val) ↔
            (x.val < m + 1 ∨ 2 * k - 1 - (m + 1) < x.val) := by omega
        simp [hiff]

lemma sign_finRevPerm_even (k : ℕ) : Perm.sign (finRevPerm (2 * k)) = (-1 : ℤˣ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · subsingleton
  · have heq : finRevPerm (2 * k) =
        swapProd (fun j => ⟨min j (2 * k - 1), by omega⟩)
          (fun j => ⟨2 * k - 1 - min j (2 * k - 1), by omega⟩) k := by
      ext x
      rw [swapProd_finRev_even k hk k le_rfl x]
      split_ifs
      · rfl
      · exfalso; omega
    rw [heq]
    apply sign_swapProd
    intro j hj hcontra
    have := congrArg Fin.val hcontra
    simp at this
    omega

/- Shared (i + j + 1)-cycle evenY2 on Fin (2 * i + 2 * j) -/

def evenY2Fun (i j x : ℕ) : ℕ :=
  if x = 2 * i - 1 then 2 * i + 2 * j - 1
  else if x = i + j then 2 * i - 1
  else if i + j < x then x - 1
  else x

def evenY2InvFun (i j x : ℕ) : ℕ :=
  if x = 2 * i + 2 * j - 1 then 2 * i - 1
  else if x = 2 * i - 1 then i + j
  else if i + j ≤ x then x + 1
  else x

lemma evenY2Fun_lt (i j x : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hx : x < 2 * i + 2 * j) :
    evenY2Fun i j x < 2 * i + 2 * j := by
  dsimp [evenY2Fun]; split_ifs <;> omega

lemma evenY2InvFun_lt (i j x : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hx : x < 2 * i + 2 * j) :
    evenY2InvFun i j x < 2 * i + 2 * j := by
  dsimp [evenY2InvFun]; split_ifs <;> omega

lemma evenY2InvFun_evenY2Fun (i j x : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hx : x < 2 * i + 2 * j) :
    evenY2InvFun i j (evenY2Fun i j x) = x := by
  have hy : evenY2Fun i j x =
      if x = 2 * i - 1 then 2 * i + 2 * j - 1
      else if x = i + j then 2 * i - 1
      else if i + j < x then x - 1
      else x := rfl
  rw [hy]
  split_ifs <;> dsimp [evenY2InvFun] <;> split_ifs <;> omega

lemma evenY2Fun_evenY2InvFun (i j x : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hx : x < 2 * i + 2 * j) :
    evenY2Fun i j (evenY2InvFun i j x) = x := by
  have hy : evenY2InvFun i j x =
      if x = 2 * i + 2 * j - 1 then 2 * i - 1
      else if x = 2 * i - 1 then i + j
      else if i + j ≤ x then x + 1
      else x := rfl
  rw [hy]
  split_ifs <;> dsimp [evenY2Fun] <;> split_ifs <;> omega

/-- Cycle (2i-1, n-1, n-2, ..., i+j) of length i+j+1 on Fin (2*i + 2*j). -/
def evenY2 (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : Perm (Fin (2 * i + 2 * j)) where
  toFun x := ⟨evenY2Fun i j x.val, evenY2Fun_lt i j x.val hi hij x.isLt⟩
  invFun x := ⟨evenY2InvFun i j x.val, evenY2InvFun_lt i j x.val hi hij x.isLt⟩
  left_inv x := by ext; exact evenY2InvFun_evenY2Fun i j x.val hi hij x.isLt
  right_inv x := by ext; exact evenY2Fun_evenY2InvFun i j x.val hi hij x.isLt

lemma evenY2_apply_val (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (x : Fin (2 * i + 2 * j)) :
    (evenY2 i j hi hij x).val = evenY2Fun i j x.val := rfl

lemma evenY2_symm_apply_val (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (x : Fin (2 * i + 2 * j)) :
    ((evenY2 i j hi hij).symm x).val = evenY2InvFun i j x.val := rfl

def evenY2PhiFun (i j r : ℕ) : ℕ :=
  if r = 0 then 2 * i - 1 else 2 * i + 2 * j - r

lemma evenY2PhiFun_lt (i j r : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hr : r < i + j + 1) :
    evenY2PhiFun i j r < 2 * i + 2 * j := by
  dsimp [evenY2PhiFun]; split_ifs <;> omega

lemma evenY2_pow_eq_one (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    evenY2 i j hi hij ^ (i + j + 1) = 1 := by
  let φ : Fin (i + j + 1) → Fin (2 * i + 2 * j) :=
    fun r => ⟨evenY2PhiFun i j r.val, evenY2PhiFun_lt i j r.val hi hij r.isLt⟩
  apply pow_eq_one_of_cycle_embed (evenY2 i j hi hij) φ
  · intro r
    ext
    rw [evenY2_apply_val]
    change evenY2Fun i j (evenY2PhiFun i j r.val) = evenY2PhiFun i j (stdCycle (i + j + 1) r).val
    rw [stdCycle_apply_val]
    have hr := r.isLt
    by_cases h0 : r.val = 0
    · have hmod : (r.val + 1) % (i + j + 1) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, h0]; dsimp [evenY2Fun, evenY2PhiFun]; split_ifs <;> omega
    · by_cases hlast : r.val = i + j
      · have hmod : (r.val + 1) % (i + j + 1) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod, hlast]; dsimp [evenY2Fun, evenY2PhiFun]; split_ifs <;> omega
      · have hmod : (r.val + 1) % (i + j + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; dsimp [evenY2Fun, evenY2PhiFun]
        simp only [h0, ↓reduceIte]; split_ifs <;> omega
  · intro x hx
    ext
    rw [evenY2_apply_val]
    unfold evenY2Fun
    split_ifs with h1 h2 h3
    · exfalso; exact hx ⟨0, by omega⟩ (by ext; dsimp [φ, evenY2PhiFun]; exact h1)
    · exfalso; exact hx ⟨i + j, by omega⟩ (by ext; dsimp [φ, evenY2PhiFun]; split_ifs <;> omega)
    · exfalso; exact hx ⟨2 * i + 2 * j - x.val, by omega⟩ (by ext; dsimp [φ, evenY2PhiFun]; split_ifs <;> omega)
    · rfl

/- Case A: i = j ≥ 2 -/

lemma comm_finRev_evenY2_eq_nat (i x : ℕ) (hi : 2 ≤ i) (hx : x < 2 * i + 2 * i) :
    (2 * i + 2 * i - 1) - evenY2Fun i i ((2 * i + 2 * i - 1) - evenY2InvFun i i x) =
    stdEvenPairFun i i x := by
  by_cases h1 : x = 2 * i + 2 * i - 1
  · subst h1
    have h1' : evenY2InvFun i i (2 * i + 2 * i - 1) = 2 * i - 1 := by dsimp [evenY2InvFun]; split_ifs <;> omega
    have h2' : evenY2Fun i i (2 * i + 2 * i - 1 - (2 * i - 1)) = 2 * i - 1 := by dsimp [evenY2Fun]; split_ifs <;> omega
    rw [h1', h2']
    dsimp [stdEvenPairFun]
    have hnot : ¬(2 * i + 2 * i - 1 < 2 * i) := by omega
    simp only [hnot, ↓reduceIte]
    have heq : 2 * i + 2 * i - 1 - 2 * i + 1 = 2 * i := by omega
    rw [heq, Nat.mod_self]; omega
  · by_cases h2 : x = 2 * i - 1
    · subst h2
      have h1' : evenY2InvFun i i (2 * i - 1) = 2 * i := by dsimp [evenY2InvFun]; split_ifs <;> omega
      have h2' : evenY2Fun i i (2 * i + 2 * i - 1 - 2 * i) = 2 * i + 2 * i - 1 := by dsimp [evenY2Fun]; split_ifs <;> omega
      rw [h1', h2']
      dsimp [stdEvenPairFun]
      have hlt : 2 * i - 1 < 2 * i := by omega
      simp only [hlt, ↓reduceIte]
      have heq : 2 * i - 1 + 1 = 2 * i := by omega
      rw [heq, Nat.mod_self]; omega
    · by_cases h3 : 2 * i ≤ x
      · have h1' : evenY2InvFun i i x = x + 1 := by dsimp [evenY2InvFun]; split_ifs <;> omega
        have h2' : evenY2Fun i i (2 * i + 2 * i - 1 - (x + 1)) = 2 * i + 2 * i - 1 - (x + 1) := by
          dsimp [evenY2Fun]; split_ifs <;> omega
        rw [h1', h2']
        dsimp [stdEvenPairFun]
        have hnot : ¬(x < 2 * i) := by omega
        simp only [hnot, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have h1' : evenY2InvFun i i x = x := by dsimp [evenY2InvFun]; split_ifs <;> omega
        have h2' : evenY2Fun i i (2 * i + 2 * i - 1 - x) = 2 * i + 2 * i - 1 - x - 1 := by
          dsimp [evenY2Fun]; split_ifs <;> omega
        rw [h1', h2']
        dsimp [stdEvenPairFun]
        have hlt : x < 2 * i := by omega
        simp only [hlt, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma comm_finRev_evenY2_eq (i : ℕ) (hi : 2 ≤ i) :
    ⁅finRevPerm (2 * i + 2 * i), evenY2 i i (by omega) le_rfl⁆ =
      stdEvenPair i i (by omega) (by omega) := by
  have hinv : (finRevPerm (2 * i + 2 * i))⁻¹ = finRevPerm (2 * i + 2 * i) :=
    inv_eq_of_mul_eq_one_right (finRevPerm_mul_self (2 * i + 2 * i))
  rw [commutatorElement_def, hinv]
  ext x
  simp only [Perm.mul_apply, Perm.inv_def]
  rw [finRevPerm_apply_val, evenY2_apply_val, finRevPerm_apply_val, evenY2_symm_apply_val,
    stdEvenPair_apply_val]
  exact comm_finRev_evenY2_eq_nat i x.val hi x.isLt

lemma sign_finRevPerm_two_add_two (i j : ℕ) :
    Perm.sign (finRevPerm (2 * i + 2 * j)) = (-1 : ℤˣ) ^ (i + j) := by
  have heq : 2 * (i + j) = 2 * i + 2 * j := by ring
  have hcongr : finRevPerm (2 * i + 2 * j) =
      Equiv.permCongr (finCongr heq) (finRevPerm (2 * (i + j))) := by
    ext x
    simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast,
      finRevPerm_apply_val]
    omega
  rw [hcongr, Perm.sign_permCongr, sign_finRevPerm_even]

lemma rep_evenPair_eq (i : ℕ) (hi : 2 ≤ i) (s : ℤˣ) :
    HasCoprimeCommRep s (stdEvenPair i i (by omega) (by omega)) := by
  have hsgn : Perm.sign (finRevPerm (2 * i + 2 * i)) = 1 := by
    rw [sign_finRevPerm_two_add_two]
    exact Even.neg_one_pow ⟨i, by ring⟩
  have hodd : Odd (orderOf (evenY2 i i (by omega) le_rfl)) :=
    odd_orderOf_of_pow_eq_one (d := i + i + 1) ⟨i, by omega⟩ (evenY2_pow_eq_one i i (by omega) le_rfl)
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨finRevPerm (2 * i + 2 * i), evenY2 i i (by omega) le_rfl,
      (comm_finRev_evenY2_eq i hi).symm, hsgn,
      pow_four_eq_one_of_mul_self (finRevPerm_mul_self _), hodd⟩
  · have hflip := HasCoprimeCommRep.flipSign_of_two_swaps
      (g := stdEvenPair i i (by omega) (by omega))
      (a := finRevPerm (2 * i + 2 * i)) (y := evenY2 i i (by omega) le_rfl)
      (s := 1)
      (comm_finRev_evenY2_eq i hi).symm hsgn
      (pow_four_eq_one_of_mul_self (finRevPerm_mul_self _)) hodd
      (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by ext; rw [evenY2_apply_val]; dsimp [evenY2Fun]; split_ifs <;> omega)
      (by ext; rw [evenY2_apply_val]; dsimp [evenY2Fun]; split_ifs <;> omega)
      (by ext; rw [finRevPerm_apply_val, finRevPerm_apply_val]; omega)
      (by ext; rw [finRevPerm_apply_val, finRevPerm_apply_val]; omega)
      (by intro h; have := congrArg Fin.val h; rw [finRevPerm_apply_val] at this; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; rw [finRevPerm_apply_val] at this; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; rw [finRevPerm_apply_val] at this; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; rw [finRevPerm_apply_val] at this; simp at this; omega)
    simpa using hflip

/- Case B: i < j via evenA2 = finRevPerm (2*i + 2*j) * swap (2*i - 1) (i + j - 1) -/

def evenA2 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : Perm (Fin (2 * i + 2 * j)) :=
  finRevPerm (2 * i + 2 * j) *
    swap (⟨2 * i - 1, by omega⟩ : Fin (2 * i + 2 * j)) ⟨i + j - 1, by omega⟩

def evenA2Fun (i j x : ℕ) : ℕ :=
  if x = 2 * i - 1 then i + j
  else if x = i + j - 1 then 2 * j
  else 2 * i + 2 * j - 1 - x

def evenA2InvFun (i j x : ℕ) : ℕ :=
  if x = i + j then 2 * i - 1
  else if x = 2 * j then i + j - 1
  else 2 * i + 2 * j - 1 - x

lemma evenA2_apply_val (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (x : Fin (2 * i + 2 * j)) :
    (evenA2 i j hi hij x).val = evenA2Fun i j x.val := by
  dsimp [evenA2]
  rw [finRevPerm_apply_val]
  by_cases h1 : x = ⟨2 * i - 1, by omega⟩
  · subst h1; rw [swap_apply_left]; simp only [Fin.val_mk, evenA2Fun]; split_ifs <;> omega
  · by_cases h2 : x = ⟨i + j - 1, by omega⟩
    · subst h2; rw [swap_apply_right]; simp only [Fin.val_mk, evenA2Fun]; split_ifs <;> omega
    · rw [swap_apply_of_ne_of_ne h1 h2]
      have hxv1 : x.val ≠ 2 * i - 1 := fun h => h1 (by ext; exact h)
      have hxv2 : x.val ≠ i + j - 1 := fun h => h2 (by ext; exact h)
      dsimp [evenA2Fun]; simp only [hxv1, hxv2, ↓reduceIte]

lemma evenA2_symm_apply_val (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (x : Fin (2 * i + 2 * j)) :
    ((evenA2 i j hi hij).symm x).val = evenA2InvFun i j x.val := by
  have hinv : (evenA2 i j hi hij).symm =
      swap (⟨2 * i - 1, by omega⟩ : Fin (2 * i + 2 * j)) ⟨i + j - 1, by omega⟩ *
      finRevPerm (2 * i + 2 * j) := by
    have hfr : (finRevPerm (2 * i + 2 * j))⁻¹ = finRevPerm (2 * i + 2 * j) :=
      inv_eq_of_mul_eq_one_right (finRevPerm_mul_self _)
    change (evenA2 i j hi hij)⁻¹ = _
    dsimp [evenA2]
    rw [mul_inv_rev, hfr, Equiv.Perm.inv_def, Equiv.symm_swap]
  rw [hinv, Perm.mul_apply]
  have hx := x.isLt
  by_cases h1 : x.val = i + j
  · have hfrx : finRevPerm (2 * i + 2 * j) x = ⟨i + j - 1, by omega⟩ := by
      ext; rw [finRevPerm_apply_val]; simp only [Fin.val_mk]; omega
    rw [hfrx, swap_apply_right]; simp only [Fin.val_mk, evenA2InvFun]; split_ifs <;> omega
  · by_cases h2 : x.val = 2 * j
    · have hfrx : finRevPerm (2 * i + 2 * j) x = ⟨2 * i - 1, by omega⟩ := by
        ext; rw [finRevPerm_apply_val]; simp only [Fin.val_mk]; omega
      rw [hfrx, swap_apply_left]; simp only [Fin.val_mk, evenA2InvFun]; split_ifs <;> omega
    · have hne1 : finRevPerm (2 * i + 2 * j) x ≠ ⟨2 * i - 1, by omega⟩ := by
        intro h; apply h2; have := congrArg Fin.val h; rw [finRevPerm_apply_val] at this; simp at this; omega
      have hne2 : finRevPerm (2 * i + 2 * j) x ≠ ⟨i + j - 1, by omega⟩ := by
        intro h; apply h1; have := congrArg Fin.val h; rw [finRevPerm_apply_val] at this; simp at this; omega
      rw [swap_apply_of_ne_of_ne hne1 hne2, finRevPerm_apply_val]
      dsimp [evenA2InvFun]; simp only [h1, h2, ↓reduceIte]

lemma evenA2_pow_four (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    evenA2 i j hi hij ^ 4 = 1 := by
  have hstep : ∀ x : ℕ, x < 2 * i + 2 * j →
      evenA2Fun i j (evenA2Fun i j (evenA2Fun i j (evenA2Fun i j x))) = x := by
    intro x hx
    by_cases h1 : x = 2 * i - 1
    · subst h1
      have e1 : evenA2Fun i j (2 * i - 1) = i + j := by dsimp [evenA2Fun]; split_ifs <;> omega
      have e2 : evenA2Fun i j (i + j) = i + j - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
      have e3 : evenA2Fun i j (i + j - 1) = 2 * j := by dsimp [evenA2Fun]; split_ifs <;> omega
      have e4 : evenA2Fun i j (2 * j) = 2 * i - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
      rw [e1, e2, e3, e4]
    · by_cases h2 : x = i + j
      · subst h2
        have e1 : evenA2Fun i j (i + j) = i + j - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
        have e2 : evenA2Fun i j (i + j - 1) = 2 * j := by dsimp [evenA2Fun]; split_ifs <;> omega
        have e3 : evenA2Fun i j (2 * j) = 2 * i - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
        have e4 : evenA2Fun i j (2 * i - 1) = i + j := by dsimp [evenA2Fun]; split_ifs <;> omega
        rw [e1, e2, e3, e4]
      · by_cases h3 : x = i + j - 1
        · subst h3
          have e1 : evenA2Fun i j (i + j - 1) = 2 * j := by dsimp [evenA2Fun]; split_ifs <;> omega
          have e2 : evenA2Fun i j (2 * j) = 2 * i - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
          have e3 : evenA2Fun i j (2 * i - 1) = i + j := by dsimp [evenA2Fun]; split_ifs <;> omega
          have e4 : evenA2Fun i j (i + j) = i + j - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
          rw [e1, e2, e3, e4]
        · by_cases h4 : x = 2 * j
          · subst h4
            have e1 : evenA2Fun i j (2 * j) = 2 * i - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
            have e2 : evenA2Fun i j (2 * i - 1) = i + j := by dsimp [evenA2Fun]; split_ifs <;> omega
            have e3 : evenA2Fun i j (i + j) = i + j - 1 := by dsimp [evenA2Fun]; split_ifs <;> omega
            have e4 : evenA2Fun i j (i + j - 1) = 2 * j := by dsimp [evenA2Fun]; split_ifs <;> omega
            rw [e1, e2, e3, e4]
          · have e1 : evenA2Fun i j x = 2 * i + 2 * j - 1 - x := by dsimp [evenA2Fun]; split_ifs <;> omega
            have e2 : evenA2Fun i j (2 * i + 2 * j - 1 - x) = x := by dsimp [evenA2Fun]; split_ifs <;> omega
            rw [e1, e2, e1, e2]
  ext x
  have h4 : (evenA2 i j hi hij ^ 4) x =
      evenA2 i j hi hij (evenA2 i j hi hij (evenA2 i j hi hij (evenA2 i j hi hij x))) := by
    simp only [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, pow_zero, one_mul, Perm.mul_apply]
  rw [h4, Perm.one_apply, evenA2_apply_val, evenA2_apply_val, evenA2_apply_val, evenA2_apply_val]
  exact hstep x.val x.isLt

lemma sign_evenA2 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    Perm.sign (evenA2 i j hi hij) = -((-1 : ℤˣ) ^ (i + j)) := by
  dsimp [evenA2]
  rw [map_mul, sign_finRevPerm_two_add_two, Perm.sign_swap]
  · simp
  · intro h; have := congrArg Fin.val h; simp at this; omega

lemma comm_evenA2_evenY2_nat (i j x : ℕ) (hi : 1 ≤ i) (hij : i < j) (hx : x < 2 * i + 2 * j) :
    evenA2Fun i j (evenY2Fun i j (evenA2InvFun i j (evenY2InvFun i j x))) =
    stdEvenPairFun i j x := by
  by_cases h1 : x = 2 * i + 2 * j - 1
  · subst h1
    have e1 : evenY2InvFun i j (2 * i + 2 * j - 1) = 2 * i - 1 := by dsimp [evenY2InvFun]; split_ifs <;> omega
    have e2 : evenA2InvFun i j (2 * i - 1) = 2 * j := by dsimp [evenA2InvFun]; split_ifs <;> omega
    have e3 : evenY2Fun i j (2 * j) = 2 * j - 1 := by dsimp [evenY2Fun]; split_ifs <;> omega
    have e4 : evenA2Fun i j (2 * j - 1) = 2 * i := by dsimp [evenA2Fun]; split_ifs <;> omega
    rw [e1, e2, e3, e4]
    dsimp [stdEvenPairFun]
    have hnot : ¬(2 * i + 2 * j - 1 < 2 * i) := by omega
    simp only [hnot, ↓reduceIte]
    have heq : 2 * i + 2 * j - 1 - 2 * i + 1 = 2 * j := by omega
    rw [heq, Nat.mod_self]; omega
  · by_cases h2 : x = 2 * i - 1
    · subst h2
      have e1 : evenY2InvFun i j (2 * i - 1) = i + j := by dsimp [evenY2InvFun]; split_ifs <;> omega
      have e2 : evenA2InvFun i j (i + j) = 2 * i - 1 := by dsimp [evenA2InvFun]; split_ifs <;> omega
      have e3 : evenY2Fun i j (2 * i - 1) = 2 * i + 2 * j - 1 := by dsimp [evenY2Fun]; split_ifs <;> omega
      have e4 : evenA2Fun i j (2 * i + 2 * j - 1) = 0 := by dsimp [evenA2Fun]; split_ifs <;> omega
      rw [e1, e2, e3, e4]
      dsimp [stdEvenPairFun]
      have hlt : 2 * i - 1 < 2 * i := by omega
      simp only [hlt, ↓reduceIte]
      have heq : 2 * i - 1 + 1 = 2 * i := by omega
      rw [heq, Nat.mod_self]
    · by_cases h3 : x = 2 * j - 1
      · subst h3
        have e1 : evenY2InvFun i j (2 * j - 1) = 2 * j := by dsimp [evenY2InvFun]; split_ifs <;> omega
        have e2 : evenA2InvFun i j (2 * j) = i + j - 1 := by dsimp [evenA2InvFun]; split_ifs <;> omega
        have e3 : evenY2Fun i j (i + j - 1) = i + j - 1 := by dsimp [evenY2Fun]; split_ifs <;> omega
        have e4 : evenA2Fun i j (i + j - 1) = 2 * j := by dsimp [evenA2Fun]; split_ifs <;> omega
        rw [e1, e2, e3, e4]
        dsimp [stdEvenPairFun]
        have hnot : ¬(2 * j - 1 < 2 * i) := by omega
        simp only [hnot, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases h4 : x = i + j - 1
        · subst h4
          have e1 : evenY2InvFun i j (i + j - 1) = i + j - 1 := by dsimp [evenY2InvFun]; split_ifs <;> omega
          have e2 : evenA2InvFun i j (i + j - 1) = i + j := by dsimp [evenA2InvFun]; split_ifs <;> omega
          have e3 : evenY2Fun i j (i + j) = 2 * i - 1 := by dsimp [evenY2Fun]; split_ifs <;> omega
          have e4 : evenA2Fun i j (2 * i - 1) = i + j := by dsimp [evenA2Fun]; split_ifs <;> omega
          rw [e1, e2, e3, e4]
          dsimp [stdEvenPairFun]
          have hnot : ¬(i + j - 1 < 2 * i) := by omega
          simp only [hnot, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases h5 : i + j ≤ x
          · have e1 : evenY2InvFun i j x = x + 1 := by dsimp [evenY2InvFun]; split_ifs <;> omega
            have e2 : evenA2InvFun i j (x + 1) = 2 * i + 2 * j - 1 - (x + 1) := by dsimp [evenA2InvFun]; split_ifs <;> omega
            have e3 : evenY2Fun i j (2 * i + 2 * j - 1 - (x + 1)) = 2 * i + 2 * j - 1 - (x + 1) := by
              dsimp [evenY2Fun]; split_ifs <;> omega
            have e4 : evenA2Fun i j (2 * i + 2 * j - 1 - (x + 1)) = x + 1 := by
              dsimp [evenA2Fun]; split_ifs <;> omega
            rw [e1, e2, e3, e4]
            dsimp [stdEvenPairFun]
            have hnot : ¬(x < 2 * i) := by omega
            simp only [hnot, ↓reduceIte]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have e1 : evenY2InvFun i j x = x := by dsimp [evenY2InvFun]; split_ifs <;> omega
            have e2 : evenA2InvFun i j x = 2 * i + 2 * j - 1 - x := by dsimp [evenA2InvFun]; split_ifs <;> omega
            have e3 : evenY2Fun i j (2 * i + 2 * j - 1 - x) = 2 * i + 2 * j - 1 - x - 1 := by
              dsimp [evenY2Fun]; split_ifs <;> omega
            have e4 : evenA2Fun i j (2 * i + 2 * j - 1 - x - 1) = x + 1 := by
              dsimp [evenA2Fun]; split_ifs <;> omega
            rw [e1, e2, e3, e4]
            dsimp [stdEvenPairFun]
            by_cases hx2i : x < 2 * i
            · simp only [hx2i, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]
            · simp only [hx2i, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma comm_evenA2_evenY2 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    ⁅evenA2 i j hi hij, evenY2 i j hi (le_of_lt hij)⁆ = stdEvenPair i j hi (by omega) := by
  rw [commutatorElement_def]
  ext x
  simp only [Perm.mul_apply, Perm.inv_def]
  rw [evenA2_apply_val, evenY2_apply_val, evenA2_symm_apply_val, evenY2_symm_apply_val,
    stdEvenPair_apply_val]
  exact comm_evenA2_evenY2_nat i j x.val hi hij x.isLt

lemma evenA2_apply_apply_of_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (x : Fin (2 * i + 2 * j))
    (h1 : x.val ≠ 2 * i - 1) (h2 : x.val ≠ i + j - 1)
    (h3 : x.val ≠ i + j) (h4 : x.val ≠ 2 * j) :
    evenA2 i j hi hij (evenA2 i j hi hij x) = x := by
  ext
  rw [evenA2_apply_val, evenA2_apply_val]
  have hx := x.isLt
  have e1 : evenA2Fun i j x.val = 2 * i + 2 * j - 1 - x.val := by
    dsimp [evenA2Fun]; simp only [h1, h2, ↓reduceIte]
  rw [e1]
  dsimp [evenA2Fun]; split_ifs <;> omega

/- Case B1: i < j, i + j even -/

lemma rep_evenPair_lt_even (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (heven : Even (i + j)) (s : ℤˣ) :
    HasCoprimeCommRep s (stdEvenPair i j hi (by omega)) := by
  have hsgn : Perm.sign (evenA2 i j hi hij) = -1 := by
    rw [sign_evenA2, heven.neg_one_pow]
  have hodd : Odd (orderOf (evenY2 i j hi (le_of_lt hij))) := by
    apply odd_orderOf_of_pow_eq_one _ (evenY2_pow_eq_one i j hi (le_of_lt hij))
    rcases heven with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · let vVal : ℕ := if i = 1 then 2 else 1
    have hvlt : vVal < 2 * i + 2 * j := by dsimp [vVal]; split_ifs <;> omega
    have hv_ne1 : vVal ≠ 2 * i - 1 := by dsimp [vVal]; split_ifs <;> omega
    have hv_ne2 : vVal ≠ i + j - 1 := by
      rcases heven with ⟨k, hk⟩; dsimp [vVal]; split_ifs <;> omega
    have hv_ne3 : vVal ≠ i + j := by
      rcases heven with ⟨k, hk⟩; dsimp [vVal]; split_ifs <;> omega
    have hv_ne4 : vVal ≠ 2 * j := by dsimp [vVal]; split_ifs <;> omega
    have hflip := HasCoprimeCommRep.flipSign_of_two_swaps
      (g := stdEvenPair i j hi (by omega))
      (a := evenA2 i j hi hij) (y := evenY2 i j hi (le_of_lt hij))
      (s := -1)
      (comm_evenA2_evenY2 i j hi hij).symm hsgn (evenA2_pow_four i j hi hij) hodd
      (u := ⟨0, by omega⟩) (v := ⟨vVal, hvlt⟩)
      (by intro h; have := congrArg Fin.val h; dsimp [vVal] at this; split_ifs at this <;> omega)
      (by ext; rw [evenY2_apply_val]; dsimp [evenY2Fun]; split_ifs <;> omega)
      (by ext; rw [evenY2_apply_val]; dsimp [evenY2Fun, vVal]; split_ifs <;> omega)
      (evenA2_apply_apply_of_ne i j hi hij ⟨0, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega))
      (evenA2_apply_apply_of_ne i j hi hij ⟨vVal, hvlt⟩ hv_ne1 hv_ne2 hv_ne3 hv_ne4)
      (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun] at this; split_ifs at this <;> omega)
      (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, vVal] at this; split_ifs at this <;> omega)
      (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, vVal] at this; split_ifs at this <;> omega)
      (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, vVal] at this; split_ifs at this <;> omega)
    simpa using hflip
  · exact ⟨evenA2 i j hi hij, evenY2 i j hi (le_of_lt hij),
      (comm_evenA2_evenY2 i j hi hij).symm, hsgn, evenA2_pow_four i j hi hij, hodd⟩

/- Case B2: i < j, i + j odd via evenY3 = evenY2 * swap 0 (n - 1) -/

def evenY3PhiFun (i j r : ℕ) : ℕ :=
  if r = 0 then 2 * i - 1
  else if r = 1 then 2 * i + 2 * j - 1
  else if r = 2 then 0
  else 2 * i + 2 * j + 1 - r

lemma evenY3PhiFun_lt (i j r : ℕ) (hi : 1 ≤ i) (hij : i < j) (hr : r < i + j + 2) :
    evenY3PhiFun i j r < 2 * i + 2 * j := by
  dsimp [evenY3PhiFun]; split_ifs <;> omega

lemma evenY3_pow_eq_one (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    (evenY2 i j hi (le_of_lt hij) *
      swap (⟨0, by omega⟩ : Fin (2 * i + 2 * j)) ⟨2 * i + 2 * j - 1, by omega⟩) ^ (i + j + 2) = 1 := by
  let pt0 : Fin (2 * i + 2 * j) := ⟨0, by omega⟩
  let ptL : Fin (2 * i + 2 * j) := ⟨2 * i + 2 * j - 1, by omega⟩
  let y := evenY2 i j hi (le_of_lt hij) * swap pt0 ptL
  let φ : Fin (i + j + 2) → Fin (2 * i + 2 * j) :=
    fun r => ⟨evenY3PhiFun i j r.val, evenY3PhiFun_lt i j r.val hi hij r.isLt⟩
  apply pow_eq_one_of_cycle_embed y φ
  · intro r
    ext
    dsimp [y]
    rw [evenY2_apply_val]
    have hsw : ∀ x : Fin (2 * i + 2 * j),
        ((swap pt0 ptL) x).val =
          if x.val = 0 then 2 * i + 2 * j - 1
          else if x.val = 2 * i + 2 * j - 1 then 0
          else x.val := by
      intro x
      by_cases h0 : x = pt0
      · subst h0; rw [swap_apply_left]; rfl
      · by_cases h2 : x = ptL
        · subst h2; rw [swap_apply_right]; dsimp [pt0, ptL]; split_ifs <;> omega
        · rw [swap_apply_of_ne_of_ne h0 h2]
          have hxv0 : x.val ≠ 0 := fun h => h0 (by ext; exact h)
          have hxv2 : x.val ≠ 2 * i + 2 * j - 1 := fun h => h2 (by ext; exact h)
          simp [hxv0, hxv2]
    rw [hsw]
    change evenY2Fun i j (if evenY3PhiFun i j r.val = 0 then 2 * i + 2 * j - 1
      else if evenY3PhiFun i j r.val = 2 * i + 2 * j - 1 then 0 else evenY3PhiFun i j r.val) =
      evenY3PhiFun i j (stdCycle (i + j + 2) r).val
    rw [stdCycle_apply_val]
    have hr := r.isLt
    by_cases h0 : r.val = 0
    · have hmod : (r.val + 1) % (i + j + 2) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      have hp : evenY3PhiFun i j r.val = 2 * i - 1 := by rw [h0]; rfl
      rw [hp, hmod]; dsimp [evenY3PhiFun]; split_ifs <;> dsimp [evenY2Fun] <;> split_ifs <;> omega
    · by_cases h1 : r.val = 1
      · have hmod : (r.val + 1) % (i + j + 2) = 2 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        have hp : evenY3PhiFun i j r.val = 2 * i + 2 * j - 1 := by rw [h1]; rfl
        rw [hp, hmod]; dsimp [evenY3PhiFun]; split_ifs <;> dsimp [evenY2Fun] <;> split_ifs <;> omega
      · by_cases h2 : r.val = 2
        · have hmod : (r.val + 1) % (i + j + 2) = 3 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          have hp : evenY3PhiFun i j r.val = 0 := by rw [h2]; rfl
          rw [hp, hmod]; dsimp [evenY3PhiFun, evenY2Fun]; split_ifs <;> omega
        · by_cases hlast : r.val = i + j + 1
          · have hmod : (r.val + 1) % (i + j + 2) = 0 := by rw [hlast, Nat.mod_self]
            have hp : evenY3PhiFun i j r.val = i + j := by
              rw [hlast]; dsimp [evenY3PhiFun]; split_ifs <;> omega
            rw [hp, hmod]; dsimp [evenY3PhiFun, evenY2Fun]; split_ifs <;> omega
          · have hmod : (r.val + 1) % (i + j + 2) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hp : evenY3PhiFun i j r.val = 2 * i + 2 * j + 1 - r.val := by
              dsimp [evenY3PhiFun]; simp only [h0, h1, h2, ↓reduceIte]
            have hp2 : evenY3PhiFun i j (r.val + 1) = 2 * i + 2 * j + 1 - (r.val + 1) := by
              dsimp [evenY3PhiFun]; split_ifs <;> omega
            rw [hp, hmod, hp2]
            split_ifs <;> dsimp [evenY2Fun] <;> split_ifs <;> omega
  · intro x hx
    dsimp [y]
    have hne0 : x ≠ pt0 :=
      fun h => hx ⟨2, by omega⟩ (h.trans (by ext; rfl))
    have hnelast : x ≠ ptL :=
      fun h => hx ⟨1, by omega⟩ (h.trans (by ext; rfl))
    have hne0' : x.val ≠ 0 := fun h => hne0 (by ext; exact h)
    have hneL' : x.val ≠ 2 * i + 2 * j - 1 := fun h => hnelast (by ext; exact h)
    rw [swap_apply_of_ne_of_ne hne0 hnelast]
    ext
    rw [evenY2_apply_val]
    unfold evenY2Fun
    split_ifs with h1 h2 h3
    · exfalso; exact hx ⟨0, by omega⟩ (by ext; dsimp [φ, evenY3PhiFun]; exact h1)
    · exfalso; exact hx ⟨i + j + 1, by omega⟩ (by ext; dsimp [φ, evenY3PhiFun]; split_ifs <;> omega)
    · exfalso; exact hx ⟨2 * i + 2 * j + 1 - x.val, by omega⟩ (by ext; dsimp [φ, evenY3PhiFun]; split_ifs <;> omega)
    · rfl

lemma commute_evenA2_swap0 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    Commute (evenA2 i j hi hij)
      (swap (⟨0, by omega⟩ : Fin (2 * i + 2 * j)) ⟨2 * i + 2 * j - 1, by omega⟩) := by
  let pt0 : Fin (2 * i + 2 * j) := ⟨0, by omega⟩
  let ptL : Fin (2 * i + 2 * j) := ⟨2 * i + 2 * j - 1, by omega⟩
  change Commute (evenA2 i j hi hij) (swap pt0 ptL)
  rw [Commute, SemiconjBy]
  ext x
  rw [Perm.mul_apply, Perm.mul_apply]
  have ha0 : evenA2 i j hi hij pt0 = ptL := by
    ext; rw [evenA2_apply_val]; dsimp [pt0, ptL, evenA2Fun]; split_ifs <;> omega
  have haL : evenA2 i j hi hij ptL = pt0 := by
    ext; rw [evenA2_apply_val]; dsimp [pt0, ptL, evenA2Fun]; split_ifs <;> omega
  by_cases hx0 : x = pt0
  · subst hx0; rw [swap_apply_left, ha0, haL, swap_apply_right]
  · by_cases hxL : x = ptL
    · subst hxL; rw [swap_apply_right, ha0, haL, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne hx0 hxL]
      have hne0' : evenA2 i j hi hij x ≠ pt0 := by
        intro h; apply hxL; exact (evenA2 i j hi hij).injective (h.trans haL.symm)
      have hneL' : evenA2 i j hi hij x ≠ ptL := by
        intro h; apply hx0; exact (evenA2 i j hi hij).injective (h.trans ha0.symm)
      rw [swap_apply_of_ne_of_ne hne0' hneL']

lemma rep_evenPair_lt_odd (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hodd_ij : Odd (i + j)) (s : ℤˣ) :
    HasCoprimeCommRep s (stdEvenPair i j hi (by omega)) := by
  let pt0 : Fin (2 * i + 2 * j) := ⟨0, by omega⟩
  let ptL : Fin (2 * i + 2 * j) := ⟨2 * i + 2 * j - 1, by omega⟩
  let σ : Perm (Fin (2 * i + 2 * j)) := swap pt0 ptL
  let y : Perm (Fin (2 * i + 2 * j)) := evenY2 i j hi (le_of_lt hij) * σ
  have hcomm : ⁅evenA2 i j hi hij, y⁆ = stdEvenPair i j hi (by omega) := by
    have hcomm_eq : ⁅evenA2 i j hi hij, y⁆ = ⁅evenA2 i j hi hij, evenY2 i j hi (le_of_lt hij)⁆ := by
      dsimp [y]
      rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
      have hswap : σ * (evenA2 i j hi hij)⁻¹ * σ⁻¹ = (evenA2 i j hi hij)⁻¹ := by
        have h1 : σ * (evenA2 i j hi hij)⁻¹ = (evenA2 i j hi hij)⁻¹ * σ :=
          (commute_evenA2_swap0 i j hi hij).inv_left.symm
        rw [h1, mul_assoc, mul_inv_cancel, mul_one]
      calc evenA2 i j hi hij * (evenY2 i j hi (le_of_lt hij) * σ) * (evenA2 i j hi hij)⁻¹ *
            (σ⁻¹ * (evenY2 i j hi (le_of_lt hij))⁻¹)
          = evenA2 i j hi hij * evenY2 i j hi (le_of_lt hij) *
            (σ * (evenA2 i j hi hij)⁻¹ * σ⁻¹) * (evenY2 i j hi (le_of_lt hij))⁻¹ := by group
        _ = evenA2 i j hi hij * evenY2 i j hi (le_of_lt hij) * (evenA2 i j hi hij)⁻¹ *
            (evenY2 i j hi (le_of_lt hij))⁻¹ := by rw [hswap]
    rw [hcomm_eq, comm_evenA2_evenY2]
  have hsgn : Perm.sign (evenA2 i j hi hij) = 1 := by
    rw [sign_evenA2, hodd_ij.neg_one_pow]; simp
  have hodd : Odd (orderOf y) := by
    apply odd_orderOf_of_pow_eq_one _ (evenY3_pow_eq_one i j hi hij)
    rcases hodd_ij with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨evenA2 i j hi hij, y, hcomm.symm, hsgn, evenA2_pow_four i j hi hij, hodd⟩
  · by_cases hsmall : i + j = 3
    · have hi1 : i = 1 := by omega
      have hj2 : j = 2 := by omega
      subst hi1; subst hj2
      have hsame : stdEvenPair 1 2 hi (by omega) =
          swap (0 : Fin 6) 1 * (swap (2 : Fin 6) 3 * swap 3 4 * swap 4 5) := by
        ext x; rw [stdEvenPair_apply_val]; fin_cases x <;> decide
      rw [hsame]
      exact rep_pair_2_4_neg
    · have hge5 : 5 ≤ i + j := by rcases hodd_ij with ⟨k, hk⟩; omega
      let uVal : ℕ := if i = 1 then 2 else 1
      let vVal : ℕ := if i = 1 then 3 else 2
      have hult : uVal < 2 * i + 2 * j := by dsimp [uVal]; split_ifs <;> omega
      have hvlt : vVal < 2 * i + 2 * j := by dsimp [vVal]; split_ifs <;> omega
      have hflip := HasCoprimeCommRep.flipSign_of_two_swaps
        (g := stdEvenPair i j hi (by omega))
        (a := evenA2 i j hi hij) (y := y)
        (s := 1)
        hcomm.symm hsgn (evenA2_pow_four i j hi hij) hodd
        (u := ⟨uVal, hult⟩) (v := ⟨vVal, hvlt⟩)
        (by intro h; have := congrArg Fin.val h; dsimp [uVal, vVal] at this; split_ifs at this <;> omega)
        (by
          dsimp [y, σ]
          have hne0 : (⟨uVal, hult⟩ : Fin (2 * i + 2 * j)) ≠ pt0 := by
            intro h; have := congrArg Fin.val h; dsimp [pt0, uVal] at this; split_ifs at this <;> omega
          have hneL : (⟨uVal, hult⟩ : Fin (2 * i + 2 * j)) ≠ ptL := by
            intro h; have := congrArg Fin.val h; dsimp [ptL, uVal] at this; split_ifs at this <;> omega
          rw [swap_apply_of_ne_of_ne hne0 hneL]
          ext; rw [evenY2_apply_val]; dsimp [evenY2Fun, uVal]; split_ifs <;> omega)
        (by
          dsimp [y, σ]
          have hne0 : (⟨vVal, hvlt⟩ : Fin (2 * i + 2 * j)) ≠ pt0 := by
            intro h; have := congrArg Fin.val h; dsimp [pt0, vVal] at this; split_ifs at this <;> omega
          have hneL : (⟨vVal, hvlt⟩ : Fin (2 * i + 2 * j)) ≠ ptL := by
            intro h; have := congrArg Fin.val h; dsimp [ptL, vVal] at this; split_ifs at this <;> omega
          rw [swap_apply_of_ne_of_ne hne0 hneL]
          ext; rw [evenY2_apply_val]; dsimp [evenY2Fun, vVal]; split_ifs <;> omega)
        (evenA2_apply_apply_of_ne i j hi hij ⟨uVal, hult⟩
          (by dsimp [uVal]; split_ifs <;> omega)
          (by dsimp [uVal]; split_ifs <;> omega)
          (by dsimp [uVal]; split_ifs <;> omega)
          (by dsimp [uVal]; split_ifs <;> omega))
        (evenA2_apply_apply_of_ne i j hi hij ⟨vVal, hvlt⟩
          (by dsimp [vVal]; split_ifs <;> omega)
          (by dsimp [vVal]; split_ifs <;> omega)
          (by dsimp [vVal]; split_ifs <;> omega)
          (by dsimp [vVal]; split_ifs <;> omega))
        (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, uVal] at this; split_ifs at this <;> omega)
        (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, uVal, vVal] at this; split_ifs at this <;> omega)
        (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, uVal, vVal] at this; split_ifs at this <;> omega)
        (by intro h; have := congrArg Fin.val h; rw [evenA2_apply_val] at this; dsimp [evenA2Fun, vVal] at this; split_ifs at this <;> omega)
      simpa using hflip

/- Main theorem for all even cycle pairs -/

theorem rep_evenPair (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (s : ℤˣ)
    (hs : s = 1 ∨ ¬(i = 1 ∧ j = 1)) :
    HasCoprimeCommRep s (Perm.sumCongr (stdCycle (2 * i)) (stdCycle (2 * j))) := by
  rw [stdEvenPair_eq_conj_sumCongr i j hi (by omega)]
  apply HasCoprimeCommRep.conj
  rcases eq_or_lt_of_le hij with rfl | hlt
  · by_cases hi1 : i = 1
    · subst hi1
      have hs1 : s = 1 := by
        rcases hs with rfl | hne
        · rfl
        · exact (hne ⟨rfl, rfl⟩).elim
      subst hs1
      have hsame : stdEvenPair 1 1 hi hi =
          swap (0 : Fin 4) 1 * swap 2 3 := by
        ext x; rw [stdEvenPair_apply_val]; fin_cases x <;> decide
      rw [hsame]
      exact rep_pair_2_2_pos
    · exact rep_evenPair_eq i (by omega) s
  · rcases Nat.even_or_odd (i + j) with heven | hodd
    · exact rep_evenPair_lt_even i j hi hlt heven s
    · exact rep_evenPair_lt_odd i j hi hlt hodd s

end ShumyatskyAlt

