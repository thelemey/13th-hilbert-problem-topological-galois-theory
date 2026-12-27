import Septic.CurveChoice
import Septic.ExternalShift
import Septic.RelativeDegree

/-! Над полем кривой C наличие нового алгебраического элемента
даёт стабильное поле кривой с точным действием. -/
namespace Septic.Curve
open IntermediateField

variable {k C E M : Type} [Field k] [Field C] [Field E] [Field M]
    [Algebra k C] [Algebra k M] [Algebra C E] [Algebra C M] [Algebra E M]
    [IsScalarTower k C M] [IsScalarTower C E M] [IsGalois E M]

theorem external_of_new (π : A7 ≃* (M ≃ₐ[E] M))
    (ht : Algebra.trdeg k C = 1) {h : E} (hh : Transcendental C h)
    (hn : NewAlgebraic C E M) : ExternalCurve k π h := by
  let D := (algebraicClosure C M).restrictScalars k
  obtain ⟨z,hz,ha⟩ := hn
  have hs (g : A7) (x : M) (hx : x ∈ D) : π g x ∈ D :=
    (map_mem_algebraicClosure_iff ((π g).restrictScalars C).toAlgHom).mpr hx
  refine ⟨D,(closure_dimension k (C := C) (E := M)).trans ht,hs,
    faithful_of_moved π D hs (mem_algebraicClosure_iff.mpr ha) hz,?_⟩
  intro he
  have hc : IsAlgebraic (algebraicClosure C M) (algebraMap E M h) := he
  have hm := mem_algebraicClosure_iff.mpr (hc.isIntegral.trans_isAlgebraic C)
  exact hh (mem_algebraicClosure_iff.mp
    ((map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom C E M)).mp hm))

end Septic.Curve
