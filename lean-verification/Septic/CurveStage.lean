import Septic.CurveInside
import Septic.SmallStage

/-! Возврат диагонального поля в башню подполей Ω. -/
namespace Septic.Curve
open IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {L : IntermediateField K Ω}

theorem stage_mono {F : IntermediateField k Ω} (h : E ≤ F) :
    (stageField L E).restrictScalars k ≤ (stageField L F).restrictScalars k := by
  rw [stageField_eq,stageField_eq]
  exact sup_le_sup_right h _

variable {T : Type} [Field T] [Algebra E T] [Algebra T Ω] [IsScalarTower E T Ω]

theorem full_inside (s : FullStage L E) [Algebra (stageField L E) T]
    [IsScalarTower (stageField L E) T Ω]
    (R : IntermediateField E T) (hi : MeetInBase E (stageField L E) R T)
    (hs : Step E ((inside Ω R).restrictScalars k)) :
    FullStage L ((inside Ω R).restrictScalars k) := by
  refine ⟨s.tower.snoc hs,le_antisymm ?_ (le_inf (s.tower.le.trans hs.le) (base_le L))⟩
  intro z hz
  let y : stageField L E := ⟨z,subset_adjoin E (L : Set Ω) hz.2⟩
  obtain ⟨u,hu⟩ := inside_meet (Ω := Ω) hi y hz.1
  have he : (u : Ω) = z := congrArg Subtype.val hu
  exact s.inter.le ⟨he ▸ u.property,hz.2⟩

theorem step_inside
    (R : IntermediateField E T) (B : IntermediateField k E)
    (hb : Algebra.trdeg k B = 2) {z : R} (ha : IsAlgebraic B (z : T))
    (hg : E⟮z⟯ = ⊤) : Step E ((inside Ω R).restrictScalars k) := by
  refine step_iff_adjoin.mpr ⟨B,by rw [hb]; norm_num,algebraMap T Ω (z : T),?_,?_⟩
  · letI : IsScalarTower B T Ω := IsScalarTower.of_algebraMap_eq fun b =>
      IsScalarTower.algebraMap_apply E T Ω (b : E)
    exact ha.algHom (IsScalarTower.toAlgHom B T Ω)
  · exact congrArg (restrictScalars k) (inside_generator Ω hg)

theorem new_inside [Algebra (stageField L E) T] [IsScalarTower (stageField L E) T Ω]
    (R : IntermediateField E T)
    (hg : adjoin R (Set.range (algebraMap (stageField L E) T)) = ⊤) (x : T) :
    algebraMap T Ω x ∈ stageField L ((inside Ω R).restrictScalars k) := by
  let F := (inside Ω R).restrictScalars k
  apply inside_generate (k := (inside Ω R).restrictScalars k) hg
  · intro a ha
    exact (stageField L F).algebraMap_mem (⟨a,ha⟩ : F)
  · intro b
    exact stage_mono (L := L) (base_le (inside Ω R)) b.property

end Septic.Curve
