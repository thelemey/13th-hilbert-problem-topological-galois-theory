import Septic.MotionsGeometricBase

/-! Записка 61. §6. Ограничение вложений при расширении базы и сохранение конечности. -/
namespace Septic.Motions
open IntermediateField Module
open scoped Classical IntermediateField
variable {B Ω I : Type} [Field B] [Field Ω] [Algebra B Ω] {z : I → Ω}

theorem point_finite [Finite I] (L : IntermediateField B Ω)
    [FiniteDimensional B (adjoin B (Set.range z))] :
    FiniteDimensional L (adjoin L (Set.range z)) := by
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  have ha := Algebra.IsAlgebraic.isAlgebraic (R:=B) (innerPoint B z i)
  have he : IsAlgebraic B (z i) := (ha.isIntegral.map (adjoin B (Set.range z)).val).isAlgebraic
  exact (he.tower_top L).isIntegral

noncomputable def pointRestriction (L : IntermediateField B Ω)
    (r : adjoin L (Set.range z) →ₐ[L] Ω) : adjoin B (Set.range z) →ₐ[B] Ω :=
  (r.restrictScalars B).comp (inclusion (show adjoin B (Set.range z) ≤
    (adjoin L (Set.range z)).restrictScalars B by
      rw [restrictScalars_adjoin_eq_sup]
      exact le_sup_right))

theorem pointRestriction_injective (L : IntermediateField B Ω) :
    Function.Injective (pointRestriction (z:=z) L) := by
  intro f g he
  apply adjoin_algHom_ext
  rintro _ ⟨i,rfl⟩
  exact DFunLike.congr_fun he (innerPoint B z i)

theorem pointRestriction_surjective (L : IntermediateField B Ω)
    (h : ∀ f : adjoin B (Set.range z) →ₐ[B] Ω,
      ∃ r : adjoin L (Set.range z) →ₐ[L] Ω, r ∘ innerPoint L z = f ∘ innerPoint B z) :
    Function.Surjective (pointRestriction (z:=z) L) := by
  intro f
  obtain ⟨r,hr⟩ := h f
  refine ⟨r,?_⟩
  apply adjoin_algHom_ext
  rintro _ ⟨i,rfl⟩
  exact congrFun hr i

theorem point_degree [Finite I] [IsAlgClosed Ω] [CharZero Ω]
    (L : IntermediateField B Ω) [CharZero B] [FiniteDimensional B (adjoin B (Set.range z))]
    (h : ∀ f : adjoin B (Set.range z) →ₐ[B] Ω,
      ∃ r : adjoin L (Set.range z) →ₐ[L] Ω, r ∘ innerPoint L z = f ∘ innerPoint B z) :
    finrank L (adjoin L (Set.range z)) = finrank B (adjoin B (Set.range z)) := by
  letI := point_finite (z:=z) L
  let e := Equiv.ofBijective _ ⟨pointRestriction_injective (z:=z) L,pointRestriction_surjective L h⟩
  have he := Nat.card_congr e
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AlgHom.card,AlgHom.card] at he
  exact he

end Septic.Motions
