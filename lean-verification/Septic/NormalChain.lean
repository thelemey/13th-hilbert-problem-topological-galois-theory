import Septic.CenterComposite
import Septic.FieldChain

/-! Записка 50. Случай нормального замыкания F₀ над K. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {L : IntermediateField K M} [IsGalois K L]

def SevenOver (E D : IntermediateField k M) : Prop :=
  let J := E ⊓ D
  let V := extendScalars (show J ≤ D from inf_le_right)
  IsGalois J V ∧ Nonempty (A7 ≃* (V ≃ₐ[J] V))

theorem seven_over (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hi : Function.Injective x) (ht : Function.Injective t)
    (ha : PairedAction E x t) (hk : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (hd : crossField k t ≤ L.restrictScalars k ⊔ E) : SevenOver E (crossField k t) := by
  letI := stage_galois L hk
  obtain ⟨π,hπ⟩ := stage_action ρ X hp hk hm
  have hu : crossField k t ≤ (stageField L E).restrictScalars k := by
    rw [stageField_eq,sup_comm]
    exact hd
  exact (fixed_cross π (X := stageValue L E ∘ X) hπ hX ha hi ht hu).2

variable [CharZero M] [IsAlgClosed M] [Algebra.IsAlgebraic K M] {F₀ : IntermediateField k M}

theorem FieldChain.normal (h : FieldChain L D E F₀) (ρ : A7 ≃* (L ≃ₐ[K] L))
    (hs : SevenOver E D)
    (hn : ¬ L ≤ normalClosure K (extendScalars (h.base.trans h.last)) M) :
    E ⊓ (L.restrictScalars k ⊔ D) = K ⊔ (E ⊓ D) := by
  let A := extendScalars (h.base.trans h.last)
  let N := normalClosure K A M
  letI : IsAlgClosure K M := ⟨inferInstance,inferInstance⟩
  letI : IsGalois K M := ⟨⟩
  letI : IsGalois K N := ⟨⟩
  have he : E ≤ N.restrictScalars k := h.last.trans (show F₀ ≤ N.restrictScalars k from
    fun _ hz => (le_normalClosure A) hz)
  obtain ⟨hg,⟨π⟩⟩ := hs
  exact center_composite (V := extendScalars (show E ⊓ D ≤ D from inf_le_right))
    ρ π hn h.base he rfl h.inside

end Septic.Descent
