import Septic.PlacesFamily

/-! Записка 59. §2. Отсутствие сжатия даёт регулярность после относительного замыкания поля аргументов. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {L : IntermediateField K Ω} [IsGalois K L]
    {ρ : A7 ≃* (L ≃ₐ[K] L)}

theorem relative_closed (hn : ¬ HasCompression k ρ) (D : Argument k K) :
    algebraicClosure (algebraicClosure D.val K) L = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have ha := (mem_algebraicClosure_iff.mp hz).restrictScalars D.val
  have he : z ∈ (⊥ : IntermediateField K L) := by
    by_contra hb
    exact hn ((compression_iff_small ρ).mpr ⟨D.val,D.property,z,hb,ha⟩)
  obtain ⟨a,rfl⟩ := mem_bot.mp he
  have hh : IsAlgebraic D.val a :=
    mem_algebraicClosure_iff.mp
      ((map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom D.val K L)).mp
        (mem_algebraicClosure_iff.mpr ha))
  exact mem_bot.mpr ⟨⟨a,mem_algebraicClosure_iff.mpr hh⟩,rfl⟩

omit [Algebra k Ω] [IsScalarTower k K Ω] in
theorem piece_extension (N : IntermediateField K Ω) (D : Argument k K) :
    piece Ω D ⊔ N ≤ (adjoin N (algebraicClosure (algebraicClosure D.val K) Ω : Set Ω)).restrictScalars K := by
  apply sup_le
  · apply adjoin_le_iff.mpr
    intro z hz
    exact subset_adjoin N _ (mem_algebraicClosure_iff.mpr
      ((show IsAlgebraic D.val z from hz).tower_top (algebraicClosure D.val K)))
  intro z hz
  exact IntermediateField.algebraMap_mem (adjoin N (algebraicClosure (algebraicClosure D.val K) Ω : Set Ω)) (⟨z,hz⟩ : N)

end Septic.Places
