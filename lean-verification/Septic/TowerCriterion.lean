import Septic.Stage

/-! Записка 39, §5. Квантор по подготовительным башням в критерии
разрешимости. Группа Галуа и действие требуются только над K. -/

namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E B : IntermediateField k Ω} {L : IntermediateField K Ω}

/-- The whole splitting field lies in the last field of one tower. -/
def SolvableByTower (K : IntermediateField k Ω) (L : IntermediateField K Ω) : Prop :=
  ∃ B : IntermediateField k Ω, Tower K B ∧ L.restrictScalars k ≤ B

theorem first_stage_drop (h : Tower K B) {z : Ω}
    (hz : z ∈ L) (hne : z ∉ K) (hm : z ∈ B) :
    ∃ E : IntermediateField k Ω, Tower K E ∧ E ⊓ L.restrictScalars k = K ∧
      Drops k E (stageField L E) Ω := by
  obtain ⟨E,B',ht,hi,hs,hn,_⟩ := h.first_drop_of_mem (base_le L) hz hne hm
  refine ⟨E,ht,hi,(drops_iff_step E _).mpr ⟨B',hs,?_⟩⟩
  intro hc
  apply hn
  apply le_antisymm _ (le_inf (ht.le.trans hs.le) (base_le L))
  have hl : L.restrictScalars k ≤ (stageField L E).restrictScalars k := by
    rw [stageField_eq]
    exact le_sup_right
  exact (le_inf ((inf_le_inf_left B' hl).trans hc) inf_le_right).trans hi.le

variable [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)

omit [IsGalois K L] in
include hρ hx in
theorem label_outside (i : Label) : (x i : Ω) ∉ K := by
  intro hm
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg⟩ := moveLabel i j
  have he : x i = algebraMap K L (⟨x i,hm⟩ : K) := Subtype.ext rfl
  have hf : ρ g (x i) = x i := by rw [he, AlgEquiv.commutes]
  rw [hρ,hg] at hf
  exact hj (hx hf)

include hρ in
theorem solve_of_drop (ht : Tower K E) (hi : E ⊓ L.restrictScalars k = K)
    (hd : Drops k E (stageField L E) Ω) :
    Step E (E ⊔ L.restrictScalars k) := by
  haveI := stage_galois L ht.le
  obtain ⟨π,_⟩ := stage_action ρ x hρ ht.le hi
  obtain ⟨F,hF,z,hz,hp⟩ := primitive_of_drop Ω π hd
  rw [← stageField_eq]
  exact step_of_primitive E (stageField L E) F hF hz hp

include hρ hx in
theorem solvable_iff_one_label (i : Label) :
    SolvableByTower K L ↔ ∃ B : IntermediateField k Ω, Tower K B ∧ (x i : Ω) ∈ B := by
  constructor
  · rintro ⟨B,ht,hl⟩
    exact ⟨B,ht,hl (x i).property⟩
  · rintro ⟨B,ht,hm⟩
    obtain ⟨E,t,hi,hd⟩ := first_stage_drop (L := L) ht (x i).property
      (label_outside ρ x hρ hx i) hm
    exact ⟨_,t.snoc (solve_of_drop ρ x hρ t hi hd),le_sup_right⟩

include hρ hx in
/-- Global algebraic form of the criterion. The triple is arbitrary
but fixed before choosing E and P. -/
theorem tower_iff_polynomial (u : Triple) :
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, Tower K E ∧
      E ⊓ L.restrictScalars k = K ∧ DependentTriple E x u := by
  constructor
  · intro hs
    obtain ⟨B,ht,hm⟩ := (solvable_iff_one_label ρ x hρ hx 0).mp hs
    obtain ⟨E,t,hi,hd⟩ := first_stage_drop (L := L) ht (x 0).property
      (label_outside ρ x hρ hx 0) hm
    exact ⟨E,t,hi,(stage_criterion ρ x hρ hx t.le hi u).mp hd⟩
  · rintro ⟨E,t,hi,hp⟩
    have hd := (stage_criterion ρ x hρ hx t.le hi u).mpr hp
    exact ⟨_,t.snoc (solve_of_drop ρ x hρ t hi hd),le_sup_right⟩

end Septic
