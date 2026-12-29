import Septic.WildEnlarged
import Septic.WildReady

/-! Записка 56. §6. Действие полной группы после смены базы на этапе с исходным пересечением. -/
namespace Septic.Wild
open IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {B E : IntermediateField K Ω} {r : K} {x : Label → Ω} {a b c : Ω}

theorem label_stage_eq (hl : B ≤ E) (x : Label → Ω) :
    stageField (labelField B x) E = labelField E x := by
  apply restrictScalars_injective K
  rw [stageField_eq]
  unfold labelField
  rw [restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup,← sup_assoc,sup_eq_left.mpr hl]

theorem over_labels [CharZero Ω] [IsAlgClosed Ω] (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg K Ω = 3)
    (hl : orientedBase K a b c x ≤ E)
    (hf : E ⊓ (septicField K a b c x).restrictScalars K = orientedBase K a b c x) :
    ∃ π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x), PermutesSeven π (labelIn E x) := by
  let B := orientedBase K a b c x
  let L := labelField B x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  obtain ⟨π,hπ⟩ := stage_action ρ _ hρ hl hf
  have ha (F : IntermediateField E Ω) (z : Label → F) (hz : ∀ i, (z i).val = x i)
      (hs : F = labelField E x)
      (σ : A7 ≃* (F ≃ₐ[E] F)) (hσ : PermutesSeven σ z) :
      ∃ π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x), PermutesSeven π (labelIn E x) := by
    subst F
    have he : z = labelIn E x := funext fun i => Subtype.ext (hz i)
    exact ⟨σ,he ▸ hσ⟩
  exact ha (stageField L E) (stageValue L E ∘ labelIn B x) (fun _ => rfl)
    (label_stage_eq hl x) π hπ

def Property (E : IntermediateField K Ω) (x : Label → Ω) (r : K) : Prop :=
  ∃ π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x),
    PermutesSeven π (labelIn E x) ∧ Enlarged π (algebraMap K E r)

end Septic.Wild
