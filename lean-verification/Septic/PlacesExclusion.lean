import Septic.PlacesRelative

/-! Записка 59. §2. Исключение поля с группой A₇ из любого конечного композита. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {L : IntermediateField K Ω} [IsGalois K L]
    {ρ : A7 ≃* (L ≃ₐ[K] L)}

omit [Algebra k Ω] [IsScalarTower k K Ω] in
theorem pile_insert (D : Argument k K) (s : Finset (Argument k K)) :
    pile Ω (insert D s) ≤ piece Ω D ⊔ pile Ω s := by
  refine iSup_le fun T => iSup_le fun h => ?_
  rcases Finset.mem_insert.mp h with rfl|hs
  · exact le_sup_left
  exact le_sup_of_le_right (le_iSup₂_of_le T hs le_rfl)

omit [Algebra k Ω] [IsScalarTower k K Ω] [IsGalois K L] in
theorem nontrivial_septic (ρ : A7 ≃* (L ≃ₐ[K] L)) : ¬ L ≤ ⊥ := by
  intro h
  obtain ⟨g,hg⟩ := exists_ne (1 : A7)
  apply hg
  apply ρ.injective
  rw [map_one]
  apply AlgEquiv.ext
  intro z
  obtain ⟨a,ha⟩ := mem_bot.mp (h z.property)
  have he : z = algebraMap K L a := Subtype.ext ha.symm
  rw [he,(ρ g).commutes];rfl

variable [CharZero K] [IsGalois K Ω]

theorem exclusion (hn : ¬ HasCompression k ρ) (s : Finset (Argument k K)) :
    ¬ L ≤ pile Ω s := by
  induction s using Finset.induction_on with
  | empty =>
    have hh : pile Ω (∅ : Finset (Argument k K)) = ⊥ := by simp [pile]
    rw [hh]
    exact nontrivial_septic ρ
  | @insert D s _ ih =>
    intro h
    apply ih
    have hh := h.trans ((pile_insert D s).trans (piece_extension _ D))
    have ht := normal_descent (pile Ω s) (relative_closed hn D)
      (fun _ => centerless_A7 ρ) (fun z => hh z.property)
    exact fun z hz => ht ⟨z,hz⟩

end Septic.Places
