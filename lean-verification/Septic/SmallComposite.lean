import Septic.BaseChange
import Septic.IndexChange

/-! Записка 42, §5. Смена базы на промежуточное поле J ⊆ F.
Явно строим U = JM внутри P и сравниваем группы Галуа. -/
namespace Septic
open IntermediateField

variable {E M F P : Type} [Field E] [Field M] [Field F] [Field P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower E F P] [IsGalois E M] [FiniteDimensional E M]

theorem small_composite (J : IntermediateField E F) (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hi : MeetInBase E M F P) :
    let U := adjoin J (Set.range (algebraMap M P))
    IsGalois J U ∧ FiniteDimensional J U ∧ Nonempty (A7 ≃* (U ≃ₐ[J] U)) := by
  intro U
  let j : M →ₐ[E] U := (IsScalarTower.toAlgHom E M P).codRestrict (U.restrictScalars E).toSubalgebra
    (fun x => subset_adjoin J (Set.range (algebraMap M P)) ⟨x,rfl⟩)
  have hg : adjoin J (Set.range j) = ⊤ := by
    apply IntermediateField.map_injective U.val
    rw [adjoin_map,← Set.range_comp]
    change U = _
    ext x
    exact ⟨fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩,by rintro ⟨a,_,rfl⟩; exact a.property⟩
  letI : IsGalois J U := composite_galois j hg
  have hh (a : M) (he : j a ∈ Set.range (algebraMap J U)) :
      a ∈ Set.range (algebraMap E M) := by
    obtain ⟨b,hb⟩ := he
    exact hi a ⟨b.val,congrArg Subtype.val hb⟩
  obtain ⟨e,_⟩ := base_change_equiv j hg hh
  let τ := ρ.trans e.symm
  letI := Finite.of_equiv A7 τ.toEquiv
  exact ⟨inferInstance,IsGalois.finiteDimensional_of_finite J U,⟨τ⟩⟩

end Septic
