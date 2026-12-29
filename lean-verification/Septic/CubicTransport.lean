import Septic.CurveEvaluation
import Septic.QuarterProjection

/-! Записка 49, §6. Две общие точки одной постоянной кубики
сопряжены над полем констант. Сопрягаются обе координаты, поэтому
нет неоднозначности знака при переносе разностей. -/
namespace Septic.Cubic
open Polynomial WeierstrassCurve Affine Quarter
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} {x y w v : M}

theorem point_evaluation (h : (W.baseChange M).toAffine.Nonsingular x y) :
    ∃ f : W.toAffine.CoordinateRing →+* M,
      (∀ p : F[X], f (algebraMap F[X] W.toAffine.CoordinateRing p) = aeval x p) ∧
        f (AdjoinRoot.root W.toAffine.polynomial) = y := by
  let j := (aeval x : F[X] →ₐ[F] M).toRingHom
  have he : W.toAffine.polynomial.eval₂ j y = 0 := by
    have hh := (equation_iff ..).mp h.1
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,toAffine] at hh
    simp only [Affine.polynomial,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      j,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_mul,map_pow,aeval_X,aeval_C]
    rw [add_mul,← add_assoc]
    exact sub_eq_zero.mpr hh
  exact ⟨AdjoinRoot.lift j y he,fun _ => AdjoinRoot.lift_of he,AdjoinRoot.lift_root he⟩

theorem point_transport [IsAlgClosed M] (hd : Algebra.trdeg F M = 1)
    (hx : Transcendental F x) (hw : Transcendental F w)
    (hp : (W.baseChange M).toAffine.Nonsingular x y)
    (hq : (W.baseChange M).toAffine.Nonsingular w v) :
    ∃ σ : M →ₐ[F] M, σ x = w ∧ σ y = v := by
  obtain ⟨f,hf,hy⟩ := point_evaluation hp
  obtain ⟨g,hg,hv⟩ := point_evaluation hq
  letI : Module.Finite F[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
  obtain ⟨σ,hσ⟩ := Curve.transport hd hx hw f g hf hg
  refine ⟨σ,?_,?_⟩
  · have hh := hσ (algebraMap F[X] W.toAffine.CoordinateRing X)
    rwa [hf,hg,aeval_X,aeval_X] at hh
  · rw [← hy,hσ,hv]

end Septic.Cubic
