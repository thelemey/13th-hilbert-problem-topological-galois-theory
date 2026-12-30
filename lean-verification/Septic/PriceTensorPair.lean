import Septic.PriceCoupled

/-! Записка 58. §8. Одно поле дробей для двух независимых от базы образов кривой. -/
namespace Septic.Price
open IntermediateField Polynomial
open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin TensorProduct
variable {k U B Ω : Type} [Field k] [Field U] [Field B] [Field Ω] [Algebra k U]
    [Algebra k B] [Algebra k Ω] [Algebra B Ω] [IsScalarTower k B Ω] {a : U}

theorem coupled_tensor [IsAlgClosed k] (i j : U →ₐ[k] Ω)
    (hu : Algebra.IsAlgebraic k⟮a⟯ U) (hi : Transcendental B (i a))
    (hj : Transcendental B (j a)) :
    ∃ (F : Type) (_ : Field F) (l r : F →+* Ω),
      (∀ b : B, Coupled l r (algebraMap B Ω b) (algebraMap B Ω b)) ∧
      ∀ x, Coupled l r (i x) (j x) := by
  let T := B ⊗[k] U
  letI : IsDomain T := integral_product k B U
  let F := FractionRing T
  have hl : Function.Injective (tensorEval B i).toRingHom := curve_tensor i hu hi
  have hr : Function.Injective (tensorEval B j).toRingHom := curve_tensor j hu hj
  let l : F →+* Ω := IsFractionRing.lift hl
  let r : F →+* Ω := IsFractionRing.lift hr
  have he (b : B) (x : U) : Coupled l r (algebraMap B Ω b * i x) (algebraMap B Ω b * j x) :=
    ⟨algebraMap T F (b ⊗ₜ[k] x),IsFractionRing.lift_algebraMap hl _,
      IsFractionRing.lift_algebraMap hr _⟩
  exact ⟨F,inferInstance,l,r,fun b => by simpa using he b 1,fun x => by simpa using he 1 x⟩

end Septic.Price
