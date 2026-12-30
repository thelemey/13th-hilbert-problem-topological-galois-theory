import Septic.CurveIndexMarkCritical
import Septic.CurveIndexPencilConstruct

/-! Записка 04. §4. Полное разложение нормированного многочлена в исходном поле функций. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
variable {a b : M} {i l : Label}

theorem ordered_injective [CharZero M] (hj : j = 1 ∨ j = 2)
    (he : orderedPoly z = sparse j a b) (hb : b ≠ 0)
    (ht : Transcendental k (modulus j a b)) : Function.Injective z := by
  intro i l hu
  by_contra hn
  have hm : 1 < (univ.filter fun q => z q = z l).card :=
    one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,l,mem_filter.mpr ⟨mem_univ _,rfl⟩,hn⟩
  have hx : (sparse j a b).IsRoot (z l) := by
    simpa [IsRoot,sparse,TrinomialRoot] using ordered_root he l
  have hp : sevenPolynomial z = sparse j a b := he
  rw [fiber_card,hp,multiplicity_one hx ((ordered_root he l).regular hj hb ht)] at hm
  exact lt_irrefl _ hm

theorem marked_factor [CharZero M] (hj : j = 1 ∨ j = 2)
    (he : orderedPoly z = sparse j a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : Transcendental k (modulus j a b)) :
    sevenPolynomial (fun i => mark j a b (z i)) = pencil j (modulus j a b) := by
  refine pencil_factor (by omega) ?_ (fun i => (ordered_root he i).marked hb)
  intro i l hi
  exact ordered_injective hj he hb ht
    (same_mark hj ha hb (ordered_root he i) (ordered_root he l) hi)

end Septic.CurveIndex
