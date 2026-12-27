import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! Записки 09, 40 и 42. Если F — поле одной буквы в расширении
с полной симметрической группой, у F нет собственных промежуточных полей. -/
namespace Septic
open IntermediateField MulAction

variable {E F N : Type} [Field E] [Field F] [Field N] [Algebra E N] [Algebra E F]
    [IsGalois E N] [FiniteDimensional E N]

theorem primitive_of_coatom (j : F →ₐ[E] N) (hm : IsCoatom j.fieldRange.fixingSubgroup)
    (J : IntermediateField E F) : J = ⊥ ∨ J = ⊤ := by
  have he : (⊤ : IntermediateField E F).map j = j.fieldRange := by
    ext x
    exact ⟨by rintro ⟨a,_,rfl⟩; exact ⟨a,rfl⟩,by rintro ⟨a,rfl⟩; exact ⟨a,trivial,rfl⟩⟩
  have h : j.fieldRange.fixingSubgroup ≤ (J.map j).fixingSubgroup :=
    fixingSubgroup_le ((map_mono j le_top).trans_eq he)
  rcases h.eq_or_lt with hh|hh
  · right
    apply IntermediateField.map_injective j
    rw [he,← IsGalois.fixedField_fixingSubgroup (J.map j),← hh,
      IsGalois.fixedField_fixingSubgroup]
  · left
    apply IntermediateField.map_injective j
    rw [IntermediateField.map_bot,← IsGalois.fixedField_fixingSubgroup (J.map j),hm.2 _ hh,
      IsGalois.fixedField_top]

theorem primitive_symmetric {ι : Type} [Nontrivial ι] (i : ι) (j : F →ₐ[E] N)
    (π : Equiv.Perm ι ≃* (N ≃ₐ[E] N))
    (hf : j.fieldRange = fixedField ((stabilizer (Equiv.Perm ι) i).map π.toMonoidHom))
    (J : IntermediateField E F) : J = ⊥ ∨ J = ⊤ := by
  apply primitive_of_coatom j _ J
  rw [hf,fixingSubgroup_fixedField]
  exact (π.mapSubgroup.isCoatom_iff _).mpr
    ((isCoatom_stabilizer_iff_preprimitive (Equiv.Perm ι) i).mpr inferInstance)

end Septic
