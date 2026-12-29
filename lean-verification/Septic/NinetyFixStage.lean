import Septic.SmallStage
import Septic.StageDegrees
import Septic.PairedAction
import Septic.TensorPair

/-! Записка 52. Полная группа сохраняется при продолжении всех перестановок с фиксацией нового образующего. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {z : Ω}

theorem fixes_adjoin (σ : Ω ≃ₐ[E] Ω) (h : σ z = z)
    (a : E⟮z⟯) : σ a = a := by
  refine tensor_eq_on_adjoin σ.toRingEquiv.toRingHom (RingHom.id Ω) (fun b => σ.commutes b)
    ?_ a
  rintro _ rfl
  exact h

theorem primitive_inside (hw : z ∈ F) (h : E ≤ F) :
    (adjoin E (insert z (Set.range (algebraMap (stageField L E) Ω)))).restrictScalars k ≤
      F ⊔ L.restrictScalars k := by
  rw [restrictScalars_adjoin_eq_sup]
  apply sup_le (h.trans le_sup_left)
  apply adjoin_le_iff.mpr
  rintro a (rfl|⟨b,rfl⟩)
  · exact (show F ≤ F ⊔ L.restrictScalars k from le_sup_left) hw
  have hh : (stageField L E).restrictScalars k ≤ F ⊔ L.restrictScalars k := by
    rw [stageField_eq]
    exact sup_le_sup_right h _
  exact hh b.property

theorem primitive_full [IsGalois K L] (s : FullStage L E)
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hs : Septic.Step E (E⟮z⟯.restrictScalars k))
    (ha : ∀ g, ∃ σ : Ω ≃ₐ[E] Ω, σ z = z ∧ ∀ a : stageField L E, σ a = (π g a).val) :
    FullStage L (E⟮z⟯.restrictScalars k) := by
  letI := stage_galois L s.tower.le
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E (stageField L E)
  refine ⟨s.tower.snoc hs,le_antisymm ?_ (le_inf (s.tower.le.trans hs.le) (base_le L))⟩
  intro u hu
  let a : stageField L E := ⟨u,subset_adjoin E (L : Set Ω) hu.2⟩
  have hh : a ∈ Set.range (algebraMap E (stageField L E)) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro ν
    obtain ⟨g,rfl⟩ := π.surjective ν
    obtain ⟨σ,hσ,hπ⟩ := ha g
    exact Subtype.ext ((hπ a).symm.trans (fixes_adjoin σ hσ ⟨u,hu.1⟩))
  obtain ⟨v,hv⟩ := hh
  have he : v.val = u := congrArg Subtype.val hv
  exact s.inter.le ⟨he ▸ v.property,hu.2⟩

end Septic.Ninety
