import Septic.IntegralProduct
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Записка 44, §9. Независимые функции со второго множителя
остаются алгебраически независимыми над полем первого. -/
namespace Septic
open scoped TensorProduct
variable {F E A ι : Type} [Field F] [Field E] [Algebra F E]
    [CommRing A] [Algebra F A]

theorem tensor_right_map_injective (f : A →ₐ[F] E) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id E E) f) := by
  let c := Algebra.TensorProduct.comm F E E
  let d := Algebra.TensorProduct.comm F E A
  let g := Algebra.TensorProduct.map f (AlgHom.id F E)
  have he (s : E ⊗[F] A) : c (Algebra.TensorProduct.map (AlgHom.id E E) f s) = g (d s) := by
    induction s with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  intro s t h
  apply d.injective
  apply tensor_left_injective f hf
  rw [← show c _ = _ from he s,← show c _ = _ from he t,h]

theorem tensor_independent {x : ι → E} (hx : AlgebraicIndependent F x) :
    AlgebraicIndependent E (fun i => (1 : E) ⊗ₜ[F] x i) := by
  let f := MvPolynomial.aeval (R := F) x
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := ι) F E).symm
  let g := Algebra.TensorProduct.map (AlgHom.id E E) f
  have he : MvPolynomial.aeval (R := E) (fun i => (1 : E) ⊗ₜ[F] x i) =
      g.comp e.toAlgHom := by
    ext i
    simp [e,g,f]
  rw [algebraicIndependent_iff_injective_aeval,he]
  exact (tensor_right_map_injective f hx).comp e.injective

end Septic
