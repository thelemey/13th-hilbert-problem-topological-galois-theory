import Septic.TensorCoefficients

/-! Записка 44, §9. Целостность тензорного квадрата исключает
появление новых алгебраических элементов. -/
namespace Septic
open IntermediateField
open scoped TensorProduct
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem closed_of_tensor_domain [IsDomain (M ⊗[F] M)] :
    algebraicClosure F M = ⊥ := by
  let C := algebraicClosure F M
  let j := Algebra.TensorProduct.map C.val (AlgHom.id F M)
  letI : IsDomain (C ⊗[F] M) :=
    Function.Injective.isDomain j (tensor_left_injective C.val C.val.injective)
  have he := Algebra.TensorProduct.isField_of_isAlgebraic F C M (.inl inferInstance)
  have hh := IntermediateField.LinearDisjoint.of_isField' he C.val (AlgHom.id F M)
  have ht : (AlgHom.id F M).fieldRange = ⊤ :=
    eq_top_iff.mpr (fun x _ => ⟨x,rfl⟩)
  have hu := hh.inf_eq_bot
  rwa [fieldRange_val,ht,inf_top_eq] at hu

end Septic
