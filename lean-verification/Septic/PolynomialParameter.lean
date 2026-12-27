import Septic.CurveModel
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Записки 45–46. Структура поля дробей кольца F[X] на поле
F(x) и замкнутость поля вычетов в начале координат. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M] {x : M}

theorem parameter_fraction (hx : Transcendental F x) :
    ∃ (_ : Algebra F[X] F⟮x⟯) (_ : Algebra F[X] M), IsFractionRing F[X] F⟮x⟯ ∧
      IsScalarTower F[X] F⟮x⟯ M ∧ (∀ p : F[X], algebraMap F[X] M p = aeval x p) := by
  let t : F⟮x⟯ := ⟨x,mem_adjoin_simple_self F x⟩
  letI : Algebra F[X] F⟮x⟯ := (aeval t : F[X] →ₐ[F] F⟮x⟯).toRingHom.toAlgebra
  letI : Algebra F[X] M := (aeval x : F[X] →ₐ[F] M).toRingHom.toAlgebra
  have he (p : F[X]) :
      algebraMap F[X] M p = algebraMap F⟮x⟯ M (algebraMap F[X] F⟮x⟯ p) :=
    aeval_algHom_apply F⟮x⟯.val t p
  letI : FaithfulSMul F[X] F⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    intro p q hp
    exact transcendental_iff_injective.mp hx
      ((he p).trans ((congrArg (algebraMap F⟮x⟯ M) hp).trans (he q).symm)))
  refine ⟨inferInstance,inferInstance,?_,IsScalarTower.of_algebraMap_eq he,fun _ => rfl⟩
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff F z.val).mp z.property
  refine ⟨p,q,(algebraMap F⟮x⟯ M).injective ?_⟩
  rw [map_div₀,← he,← he]
  exact h

theorem origin_maximal (F : Type) [Field F] : (Ideal.span {(X : F[X])}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_X

attribute [local instance] Ideal.Quotient.field

theorem origin_closed (F : Type) [Field F] [IsAlgClosed F] :
    letI := origin_maximal F
    IsAlgClosed (F[X] ⧸ Ideal.span {(X : F[X])}) := by
  letI := origin_maximal F
  have he : Ideal.span {X - C (0:F)} = Ideal.span {(X : F[X])} := by rw [map_zero,sub_zero]
  exact IsAlgClosed.of_ringEquiv F _
    ((quotientSpanXSubCAlgEquiv (0 : F)).symm.toRingEquiv.trans (Ideal.quotEquivOfEq he))

end Septic
