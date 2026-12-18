module

public import Mathlib

/-!
# Shumyatsky's theorem for alternating groups (Kourovka Notebook, Problem 18.117)

Statement module (audit surface).

* `kourovka_18_117.variants.alternating`: for every `n ≥ 5`, every element of the alternating
  group `Aₙ` is a commutator `⁅x, y⁆` of two elements `x, y ∈ Aₙ` whose orders are coprime.

The statement is word-for-word the one in formal-conjectures,
`FormalConjectures/Kourovka/18_117.lean` (P. Shumyatsky, Forum Math. 27 (2015), Theorem 3.1).
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«18.117»

/--
Every element of the alternating group $A_n$ with $n \ge 5$ is a commutator of two elements of
coprime orders [Sh15, Theorem 3.1]. The paper proves more: one element has odd order and the
other has order dividing $4$.
-/
theorem kourovka_18_117.variants.alternating (n : ℕ) (hn : 5 ≤ n) :
    ∀ g : alternatingGroup (Fin n), ∃ x y : alternatingGroup (Fin n),
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  sorry


end Kourovka.«18.117»

namespace Kourovka
/-- The same statement as `kourovka_18_117.variants.alternating`, under a name whose components
are plain identifiers (Palomar's comparator configuration accepts only canonical identifier
components, so the upstream name, which contains the escaped component `«18.117»`, cannot be
listed there). -/
theorem kourovka_18_117_variants_alternating (n : ℕ) (hn : 5 ≤ n) :
    ∀ g : alternatingGroup (Fin n), ∃ x y : alternatingGroup (Fin n),
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) :=
  Kourovka.«18.117».kourovka_18_117.variants.alternating n hn

end Kourovka
