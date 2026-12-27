import Septic.ThreeShifts
import Septic.TowerDirections

/-! Записка 41, §§1–2. Глобальный критерий с тремя заранее
выбранными сдвигами. Группа на подготовительном этапе сохранена. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed k]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}

def ShiftAt (L : IntermediateField K Ω) (E : IntermediateField k Ω)
    (x : Label → L) (u : Triple) (t : E) : Prop :=
  ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (y : Label → stageField L E),
    PermutesSeven π (stageValue L E ∘ x) ∧ PermutesSeven π y ∧
    Function.Injective y ∧ ∑ j, y j = 0 ∧
    wedge k (y ∘ u) = 0 ∧
    wedge k ((fun j => y j + algebraMap E (stageField L E) t) ∘ u) ≠ 0

variable [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)
    {b : Fin 3 → K} (hb : IsTranscendenceBasis k b)

omit [IsAlgClosed k] [CharZero Ω] in
theorem stage_parameters (hb : IsTranscendenceBasis k b) (t : Tower K E) :
    IsTranscendenceBasis k (inclusion t.le ∘ b) := by
  apply (hb.1.map' (f := inclusion t.le) (inclusion t.le).injective).isTranscendenceBasis_of_trdeg_le_of_finite
  rw [t.trdeg,hb.cardinalMk_eq_trdeg]

include hρ hx hb in
theorem tower_iff_three_shifts (u : Triple) :
    SolvableByTower K L ↔ ∃ (E : IntermediateField k Ω) (t : Tower K E),
      E ⊓ L.restrictScalars k = K ∧ ∃ i : Fin 3, ShiftAt L E x u (inclusion t.le (b i)) := by
  rw [tower_iff_polynomial ρ x hρ hx u]
  constructor
  · rintro ⟨E,t,hi,h⟩
    haveI := stage_galois L t.le
    obtain ⟨π,hπ⟩ := stage_action ρ x hρ t.le hi
    letI := Finite.of_equiv A7 π.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E (stageField L E)
    have hc := (drops_iff_compression π Ω).mp ((stage_criterion ρ x hρ hx t.le hi u).mpr h)
    have hj : Function.Injective (stageValue L E ∘ x) := by
      intro i j he
      exact hx (Subtype.ext (congrArg (fun z : stageField L E => (z : Ω)) he))
    obtain ⟨z,y,i,hz,_,he,hy,hs,_,_,hw,hn⟩ :=
      (three_shifts π hπ hj (stage_parameters hb t) 0 u).mp hc
    refine ⟨E,t,hi,i,π,y,hπ,hy,hs,?_,hw,hn⟩
    rw [trace_seven π hy _ (degree_seven π hπ hj 0) hz.symm,he,map_zero]
  · rintro ⟨E,t,hi,_,π,y,_,hy,hs,_,hw,_⟩
    haveI := stage_galois L t.le
    exact ⟨E,t,hi,(stage_criterion ρ x hρ hx t.le hi u).mp
      ((drops_iff_compression π Ω).mpr (compression_of_orbit π u hy hs hw))⟩

end Septic
