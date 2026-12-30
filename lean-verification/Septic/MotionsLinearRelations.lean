import Septic.MotionsFormsClosed
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Записка 61. §6. Линейное продолжение функционала, заданного точкой образа. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}
variable {M : Type} [Field M] [Algebra k M] {y : J → M}
open scoped TensorProduct

theorem linear_factor {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module k V] [Module k W] [Module k U] (f : V →ₗ[k] W) (g : V →ₗ[k] U)
    (h : ∀ v, f v = 0 → g v = 0) : ∃ L : W →ₗ[k] U, ∀ v, L (f v) = g v := by
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L,hL⟩ := (g.comp r).exists_extend
  refine ⟨L,fun v => ?_⟩
  have he : f (r (f.rangeRestrict v)) = f v := congrArg Subtype.val
    (DFunLike.congr_fun hr (f.rangeRestrict v))
  have hz := h (r (f.rangeRestrict v)-v) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hz
  exact (DFunLike.congr_fun hL (f.rangeRestrict v)).trans hz

noncomputable def linearExtension (L : MvPolynomial I k →ₗ[k] M) :
    MvPolynomial I M →ₗ[k] M :=
  (TensorProduct.lift (LinearMap.mul k M)).comp ((L.lTensor M).comp
    ((algebraTensorAlgEquiv k M).symm.toLinearMap.restrictScalars k))

theorem linearExtension_apply (L : MvPolynomial I k →ₗ[k] M) (P : MvPolynomial I k) (c : M) :
    linearExtension L (c • MvPolynomial.map (algebraMap k M) P) = c * L P := by
  rw [← algebraTensorAlgEquiv_tmul]
  change TensorProduct.lift (LinearMap.mul k M)
    ((L.lTensor M) ((algebraTensorAlgEquiv k M).symm
      ((algebraTensorAlgEquiv k M) (c ⊗ₜ[k] P)))) = _
  rw [AlgEquiv.symm_apply_apply,LinearMap.lTensor_tmul,TensorProduct.lift.tmul]
  rfl

end Septic.Motions
