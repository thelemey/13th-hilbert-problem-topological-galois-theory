import Septic.HasseCechOperator

/-! Записка 55. §5. Сравнение Фробениуса на накрытии с оператором на факторе. Критерий для границ. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17] [IsAlgClosed k]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

omit [CharP k 17] [IsAlgClosed k] in
theorem rise_sections (p : Chains k four) :
    sections m (rise p) = Wedges.phi M four (sections m p) := by
  apply (powerCoordinates m.roots.inj four).injective
  funext J
  change coefficient z J _ = coefficient z J _
  rw [section_coeff,frobenius_section m.roots.inj m.roots.roots,rise,map_sum]
  apply sum_congr rfl
  intro I _
  rw [map_mul,realize_poly,eval_minor_matrix,map_pow,section_coeff,mul_comm]

omit [CharP k 17] [IsAlgClosed k] in
theorem class_zero (p : Chains k four) : cls p = 0 ↔ read k four p = 0 := by
  rw [← class_coordinates]
  exact ((map_eq_zero_iff _ (modes k four).injective)).symm

theorem read_rise_zero (p : Chains k four) :
    read k four (rise p) = 0 ↔ read k four p = 0 := by
  rw [← class_zero,← class_zero,← induced_class]
  exact map_eq_zero_iff _ induced_bijective.1

def Splits (x : Exterior M four) :=
  ∃ y u : Exterior M four, OnLeft σ y ∧ OnRight σ u ∧ x = y + u

include m hσ

theorem frobenius_splits (hx : OnOverlap σ x) :
    Splits σ (Wedges.phi M four x) ↔ Splits σ x := by
  obtain ⟨p,rfl,_⟩ := overlap_sections m σ hσ hx
  rw [← rise_sections]
  exact (exact_at_chains m σ hσ (rise p)).symm.trans
    ((read_rise_zero p).trans (exact_at_chains m σ hσ p))

theorem cohomology_action (hx : OnOverlap σ x) :
    ∃ p : Chains k four, sections m p = x ∧
      sections m (rise p) = Wedges.phi M four x ∧
      inducedFrob k four (cls p) = cls (rise p) ∧
      modes k four (cls (rise p)) =
        (HW k four).mulVec (fun i => (modes k four (cls p) i)^17) := by
  obtain ⟨p,rfl,_⟩ := overlap_sections m σ hσ hx
  exact ⟨p,rfl,rise_sections m p,induced_class p,read_rise p⟩


end Cech

end Septic.HasseWitt
