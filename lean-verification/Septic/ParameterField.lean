import Septic.ParameterMotion

/-! Записка 44, §9. Переход между полем, порождённым внутри
промежуточного поля, и его образом в общем надполе. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem simple_generates (F : Type) [Field F] [Algebra F Ω] (t : Ω) :
    adjoin F ({⟨t,mem_adjoin_simple_self F t⟩} : Set F⟮t⟯) = ⊤ := by
  let z : F⟮t⟯ := ⟨t,mem_adjoin_simple_self F t⟩
  have he : lift F⟮z⟯ = F⟮t⟯ := lift_adjoin_simple F _ z
  apply eq_top_iff.mpr
  intro x _
  have hx : (x : Ω) ∈ lift F⟮z⟯ := by rw [he]; exact x.property
  obtain ⟨b,hb,hbx⟩ := hx
  have he' : b = x := Subtype.ext hbx
  exact he' ▸ hb

theorem algebraic_inside {E : IntermediateField F Ω} (D : IntermediateField F E)
    {x : Ω} (hx : IsAlgebraic (lift D) x) :
    letI : Algebra D Ω := ((algebraMap E Ω).comp (algebraMap D E)).toAlgebra
    IsAlgebraic D x := by
  letI : Algebra D Ω := ((algebraMap E Ω).comp (algebraMap D E)).toAlgebra
  letI : Algebra (lift D) D := (liftAlgEquiv D).symm.toAlgHom.toAlgebra
  letI : IsScalarTower (lift D) D Ω := IsScalarTower.of_algebraMap_eq fun a => by
    exact congrArg Subtype.val ((liftAlgEquiv D).apply_symm_apply a).symm
  exact hx.tower_top D

end Septic
