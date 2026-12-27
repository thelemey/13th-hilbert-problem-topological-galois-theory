import Septic.SquareOrbit
import Septic.TowerCriterion

/-! Записка 41, §§6, 9. Глобальный критерий через Θ и прямое
направление теоремы 6. -/
namespace Septic
open Polynomial IntermediateField

theorem compression_iff_theta {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [CharZero M] [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    {x : Label → M} (hρ : PermutesSeven ρ x) (hx : Function.Injective x) :
    HasCompression k ρ ↔ ∃ y, PermutesSeven ρ y ∧ Function.Injective y ∧ theta k y = 0 := by
  constructor
  · intro hc
    obtain ⟨P,hp,hd,he⟩ := (compression_iff_polynomial ρ hρ hx crossSlots).mp hc
    let y (i : Label) := aeval (x i) P
    have hy : PermutesSeven ρ y := by
      intro g i
      unfold y
      rw [← hρ,aeval_algHom_apply]
    have hr : Realizes E x := fun g => ⟨ρ g,hρ g⟩
    have hi : Function.Injective y := separates hr hx hp hd
    have r : Realizes k y := fun g => ⟨(ρ g).restrictScalars k,hy g⟩
    exact ⟨y,hy,hi,theta_of_wedge r hi crossSlots ((wedge_zero_iff_dependent k _).mpr he)⟩
  · rintro ⟨y,hy,hi,ht⟩
    exact compression_of_theta ρ hy hi ht

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}

def ThetaAt (L : IntermediateField K Ω) (E : IntermediateField k Ω) (x : Label → L) : Prop :=
  ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (y : Label → stageField L E),
    PermutesSeven π (stageValue L E ∘ x) ∧ PermutesSeven π y ∧ Function.Injective y ∧ theta k y = 0

def PreservesSquare (L : IntermediateField K Ω) (x : Label → L) : Prop :=
  ∀ E : IntermediateField k Ω, Tower K E → E ⊓ L.restrictScalars k = K →
    ∀ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (y : Label → stageField L E),
      PermutesSeven π (stageValue L E ∘ x) → PermutesSeven π y → Function.Injective y →
      (theta k y = 0 ↔ theta k (fun j => y j ^ 2) = 0)

variable [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)

include hρ hx

theorem tower_iff_theta :
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, Tower K E ∧
      E ⊓ L.restrictScalars k = K ∧ ThetaAt L E x := by
  constructor
  · intro hs
    obtain ⟨B,t,hb⟩ := (solvable_iff_one_label ρ x hρ hx 0).mp hs
    obtain ⟨E,s,hi,hd⟩ := first_stage_drop (L := L) t (x 0).property
      (label_outside ρ x hρ hx 0) hb
    haveI := stage_galois L s.le
    obtain ⟨π,hπ⟩ := stage_action ρ x hρ s.le hi
    have hj : Function.Injective (stageValue L E ∘ x) := by
      intro i j he
      exact hx (Subtype.ext (congrArg (fun z : stageField L E => (z : Ω)) he))
    obtain ⟨y,hy,hj',hz⟩ := (compression_iff_theta π hπ hj).mp
      ((drops_iff_compression π Ω).mp hd)
    exact ⟨E,s,hi,π,y,hπ,hy,hj',hz⟩
  · rintro ⟨E,t,hi,π,y,_,hy,hj,hz⟩
    haveI := stage_galois L t.le
    have hd := (drops_iff_compression π Ω).mpr (compression_of_theta π hy hj hz)
    exact ⟨_,t.snoc (solve_of_drop ρ x hρ t hi hd),le_sup_right⟩

theorem no_solution_square (hn : ¬SolvableByTower K L) : PreservesSquare L x := by
  intro E t hi π y hπ hy hj
  have hf : ¬ThetaAt L E x := fun h => hn ((tower_iff_theta ρ x hρ hx).mpr ⟨E,t,hi,h⟩)
  have hr : Realizes E y := fun g => ⟨π g,hy g⟩
  constructor
  · exact fun hz => (hf ⟨π,y,hπ,hy,hj,hz⟩).elim
  · exact fun hz => (hf ⟨π,_,hπ,PermutesSeven.square π hy,square_injective hr hj,hz⟩).elim

end Septic
