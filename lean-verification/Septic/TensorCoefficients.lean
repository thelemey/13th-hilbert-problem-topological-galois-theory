import Septic.RegularTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Записка 44, §9. Коэффициенты тензора по базису второго поля
согласованы с любым отображением первой алгебры. -/
namespace Septic
open Module
open scoped TensorProduct
variable {k E A B ι : Type} [Field k] [Field E] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [DecidableEq ι]

theorem tensor_coefficient (b : Basis ι k E) (f : A →ₐ[k] B) (t : A ⊗[k] E) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b
      (Algebra.TensorProduct.map f (AlgHom.id k E) t) i =
    f (TensorProduct.equivFinsuppOfBasisRight b t i) := by
  induction t with
  | zero => simp
  | tmul a e =>
    simp only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,map_smul]
  | add s t hs ht => rw [map_add,map_add,Finsupp.add_apply,hs,ht,map_add,Finsupp.add_apply,map_add]

theorem tensor_nonzero_coefficient (b : Basis ι k E) {t : A ⊗[k] E} (ht : t ≠ 0) :
    ∃ i, TensorProduct.equivFinsuppOfBasisRight b t i ≠ 0 := by
  by_contra! h
  apply ht
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  rw [map_zero]
  exact Finsupp.ext h

theorem tensor_left_injective (f : A →ₐ[k] B) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k E)) := by
  classical
  let b := Module.Free.chooseBasis k E
  intro s t h
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  apply hf
  rw [← tensor_coefficient,← tensor_coefficient,h]

end Septic
