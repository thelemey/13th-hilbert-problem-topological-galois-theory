import Septic.GapGenus
import Septic.SepticSigns

/-! Записка 45. Теорема 1 в терминах лакун Вейерштрасса.
В каждой точке геометрической кривой не менее двенадцати
различных лакун. В гамильтоновом случае их не менее пятнадцати. -/
namespace Septic
open IntermediateField
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [CharZero E] [CharZero k] [IsAlgClosed k]
    [CharZero M]

theorem septic_gaps [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    {y : Label → M} (hy : PermutesSeven ρ y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3)
    (hr : crossRank k y = 3) (hz : crossRank k (fun i => y i ^ 2) = 2) :
    GenusBounds (signsConstants k y) (signsCurve k y) (HasHamilton y) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  have hu : Algebra.trdeg k (AlgebraicClosure M) = 3 := by
    rw [← trdeg_add_eq k M,trdeg_eq_zero (R := M),add_zero,hm]
  letI : IsAlgClosed (signsConstants k y) := geometric_closed (signsMap k M) y
  have h : CurveField (signsConstants k y) (signsCurve k y) :=
    geometric_curve (signsMap k M) y (fg_finite_extension hf) hm hu hz
  exact h.genus_bounds (septic_signs ρ hy hi hf ht hr hz)

end Septic
