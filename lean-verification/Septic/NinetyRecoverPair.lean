import Septic.NinetyRecoverMultiple
import Septic.NinetyTarget

/-! Записка 52. §8. Перенос делимости с поля меток на поле неупорядоченной критической пары и поле нормировки. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
open Descent Diagram
variable {k Ω : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {B : Quarter.Frame Ω}

theorem Witness.divisibility [IsGalois K L] [Algebra.IsAlgebraic K Ω]
    (hw : Witness L E x w t B) (ρ : A7 ≃* (L ≃ₐ[K] L))
    (hm : Multiple (L.restrictScalars k) w)
    (ht : crossField k t = labelField k w) :
    90 ∣ extensionDegree K (coordinates K (branchQuad B)) ∧
    90 ∣ extensionDegree K (coordinates K (entries B)) := by
  let J := coordinates K (branchQuad B)
  have hc := hw.1.chain
  have he : extensionDegree K J = extensionDegree (L.restrictScalars k) (J ⊔ L.restrictScalars k) :=
    degree_over_L ρ hc.base hc.full
  have hp : 0 < extensionDegree K J := Descent.finite_coordinates _
  have hs : labelField k w ≤ J ⊔ L.restrictScalars k := by
    rw [← ht,sup_comm]
    exact hc.inside
  have hd : 90 ∣ extensionDegree K J := by
    rw [he] at hp ⊢
    exact hm _ le_sup_right hp (fun a => hs (subset_adjoin k _ (Set.mem_range_self a)))
  refine ⟨hd,?_⟩
  rw [← degree_mul hc.base hc.last]
  exact dvd_mul_of_dvd_left hd _

end Septic.Ninety
