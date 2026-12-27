import Septic.BadAt
import Septic.IndexChange

/-! Записка 42, §5. Если нормальное замыкание не содержит нижнего
расширения, направление индекса шесть, определённое внизу, сохраняет индекс.
Для этого направления импликация не требует отдельной проверки пересечения. -/
namespace Septic
open Module IntermediateField

theorem smaller_closure {E J F Ω : Type} [Field E] [Field J] [Field F] [Field Ω]
    [Algebra E J] [Algebra E F] [Algebra E Ω] [Algebra J F] [Algebra J Ω] [Algebra F Ω]
    [IsScalarTower E J F] [IsScalarTower E J Ω] [IsScalarTower J F Ω] [IsScalarTower E F Ω] :
    (normalClosure J F Ω).restrictScalars E ≤ normalClosure E F Ω := by
  let j := IsScalarTower.toAlgHom E F Ω
  have h (x : J) : algebraMap J Ω x ∈ (normalClosure E F Ω).toSubfield := by
    rw [IsScalarTower.algebraMap_apply J F Ω]
    exact j.fieldRange_le_normalClosure ⟨algebraMap J F x,rfl⟩
  let N := (normalClosure E F Ω).toSubfield.toIntermediateField h
  suffices normalClosure J F Ω ≤ N from fun _ hx => this hx
  apply normalClosure_le_iff.mpr
  intro f x hx
  exact (f.restrictScalars E).fieldRange_le_normalClosure hx

variable {k J U F P Ω : Type} [Field k] [Field J] [Field U] [Field F] [Field P] [Field Ω]
    [Algebra k J] [Algebra k U] [Algebra k F] [Algebra k P]
    [Algebra J U] [Algebra J F] [Algebra J P] [Algebra U P] [Algebra F P]
    [Algebra J Ω] [Algebra U Ω] [Algebra P Ω] [IsScalarTower J F P]
    [IsScalarTower J U Ω] [IsScalarTower U P Ω] [IsScalarTower J P Ω]
    [IsScalarTower k J U] [IsScalarTower k F P]
    [CharZero J] [CharZero F] [IsGalois J U] [IsGalois F P] [IsGalois J Ω]
    [FiniteDimensional J U] [FiniteDimensional J F] [FiniteDimensional F P]
    {δ : Derivation k J J} {η : Derivation k F F}
    {A : IntermediateField J U} {B : IntermediateField F P}

theorem badAt_restrict (ρ : A7 ≃* (U ≃ₐ[J] U)) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hf : ExtendsDerivation δ η) (ha : finrank J A = 7)
    (hn : ¬∀ x : U, algebraMap U Ω x ∈ normalClosure J F Ω)
    (hs : BadAt η B) : BadAt δ A := by
  obtain ⟨d,hd,_⟩ := unique_extension (M := U) δ
  obtain ⟨D,hv,_⟩ := unique_extension (M := P) η
  obtain ⟨he,hb⟩ := (badAt_iff hv B).mp hs
  refine ⟨?_,d,hd,?_⟩
  · obtain ⟨a,hs⟩ := direction_nonzero (E := J) he
    intro h
    apply hs
    rw [hf a,h,Derivation.zero_apply,map_zero]
  · rcases directionIndex_dichotomy ρ hd A ha with h|h
    · exact (hn (jump_normal ρ τ hd hf hv ha h.1 hb)).elim
    · exact h.1

end Septic
