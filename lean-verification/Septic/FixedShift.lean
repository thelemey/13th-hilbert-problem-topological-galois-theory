import Septic.ExternalShift
import Septic.ShiftTower

/-! Записка 41, теорема 1. Внешняя геометрическая посылка
сформулирована отдельно. Два прямых следствия от неё не зависят. -/
namespace Septic
open Module IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}

def PreservesShift (L : IntermediateField K Ω) (x : Label → L) (u : Triple) (h : K) : Prop :=
  ∀ (E : IntermediateField k Ω) (t : Tower K E), E ⊓ L.restrictScalars k = K →
    ∀ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (y : Label → stageField L E),
      PermutesSeven π (stageValue L E ∘ x) → PermutesSeven π y → Function.Injective y →
      (wedge k (y ∘ u) = 0 ↔
        wedge k ((fun i => y i + algebraMap E (stageField L E) (inclusion t.le h)) ∘ u) = 0)

def PreservesCenteredShift (L : IntermediateField K Ω) (x : Label → L)
    (u : Triple) (h : K) : Prop :=
  ∀ (E : IntermediateField k Ω) (t : Tower K E), E ⊓ L.restrictScalars k = K →
    ¬ ShiftAt L E x u (inclusion t.le h)

/-- The existence assertion needed from Lemma 3. No differential or
solvability conclusion enters this hypothesis. -/
def CurveAfterDrop (L : IntermediateField K Ω) (x : Label → L) (h : K) : Prop :=
  ∀ (E : IntermediateField k Ω), Tower K E → E ⊓ L.restrictScalars k = K →
    Drops k E (stageField L E) Ω →
    ∃ (B : IntermediateField k Ω) (t : Tower K B), B ⊓ L.restrictScalars k = K ∧
      ∃ π : A7 ≃* (stageField L B ≃ₐ[B] stageField L B),
        PermutesSeven π (stageValue L B ∘ x) ∧ ExternalCurve k π (inclusion t.le h)

theorem PreservesShift.centered {x : Label → L} {u : Triple} {h : K}
    (hs : PreservesShift L x u h) : PreservesCenteredShift L x u h := by
  rintro E t hi ⟨π,y,hπ,hy,hj,_,hw,hn⟩
  exact hn ((hs E t hi π y hπ hy hj).mp hw)

variable [CharZero Ω] [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)

include hρ in
theorem no_solution_preserves (u : Triple) (h : K) (hn : ¬SolvableByTower K L) :
    PreservesShift L x u h := by
  intro E t hi π y _ hy hj
  haveI := stage_galois L t.le
  have hf : ¬ HasCompression k π := by
    intro hc
    have hd := (drops_iff_compression π Ω).mpr hc
    exact hn ⟨_,t.snoc (solve_of_drop ρ x hρ t hi hd),le_sup_right⟩
  constructor
  · intro hw
    exact (hf (compression_of_orbit π u hy hj hw)).elim
  · intro hw
    exact (hf (compression_of_orbit π u (PermutesSeven.translate π hy (inclusion t.le h))
      (fun i j he => hj (add_right_cancel he)) hw)).elim

variable [CharZero k] [IsAlgClosed k] {b : Fin 3 → K} (hb : IsTranscendenceBasis k b)

omit [CharZero Ω] in
include hρ hx hb in
theorem centered_forbids_solution (u : Triple) {h : K} (hc : CurveAfterDrop L x h)
    (hs : PreservesCenteredShift L x u h) : ¬SolvableByTower K L := by
  intro sol
  obtain ⟨B,t,hm⟩ := (solvable_iff_one_label ρ x hρ hx 0).mp sol
  obtain ⟨E,s,hi,hd⟩ := first_stage_drop (L := L) t (x 0).property
    (label_outside ρ x hρ hx 0) hm
  obtain ⟨F,v,hF,π,hπ,he⟩ := hc E s hi hd
  haveI := stage_galois L v.le
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite F (stageField L F)
  have hj : Function.Injective (stageValue L F ∘ x) := by
    intro i j h
    exact hx (Subtype.ext (congrArg (fun z : stageField L F => (z : Ω)) h))
  obtain ⟨y,hy,hj',hz,hw⟩ := external_shift π hπ hj (stage_parameters hb v) he
  exact hs F v hF ⟨π,y,hπ,hy,hj',hz,hw u⟩

include hρ hx hb in
theorem fixed_shift_of_curve (u : Triple) {h : K} (hc : CurveAfterDrop L x h) :
    (¬SolvableByTower K L ↔ PreservesShift L x u h) ∧
    (PreservesShift L x u h ↔ PreservesCenteredShift L x u h) := by
  have f := no_solution_preserves ρ x hρ u h
  have g := centered_forbids_solution ρ x hρ hx hb u hc
  exact ⟨⟨f,fun a => g a.centered⟩,⟨PreservesShift.centered,fun a => f (g a)⟩⟩

end Septic
