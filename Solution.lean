module

public import ShumyatskyAlt

/-!
# Shumyatsky's theorem for alternating groups: proof

Same declaration as `Challenge`, proved from the development in `ShumyatskyAlt/`.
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
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) :=
  ShumyatskyAlt.kourovka_18_117_variants_alternating n hn

end Kourovka.«18.117»
