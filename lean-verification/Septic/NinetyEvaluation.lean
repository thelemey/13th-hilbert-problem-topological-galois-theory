import Septic.NinetyDominance
import Septic.TowerCriterion
import Septic.SlotAction
import Septic.TwoParameters

/-! Записка 52. Если значение фиксированного многочлена лежит в базе, для присоединения аргумента достаточно одного параметра. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {z : Ω}

def Test (L : IntermediateField K Ω) (x : Ω) (l : k) : Prop :=
  ∃ E : IntermediateField k Ω, Tower K E ∧ E ⊓ L.restrictScalars k = K ∧
    ∃ w ∈ E⟮x⟯, w ∉ E ∧ f (algebraMap k Ω l) w ∈ E

theorem single_parameter {l : k} {w : Ω} (h : f (algebraMap k Ω l) w ∈ E) :
    Septic.Step E (E ⊔ k⟮w⟯) := by
  let s := f (algebraMap k Ω l) w
  let D := k⟮s⟯
  have hd : Algebra.trdeg k D ≤ 1 := by
    have hh := trdeg_generators k (fun _ : Unit => s)
    have he : Set.range (fun _ : Unit => s) = {s} := by
      ext a
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(),(Set.mem_singleton_iff.mp h).symm⟩⟩
    rw [he,Cardinal.mk_unit] at hh
    exact hh
  refine ⟨D,adjoin_simple_le_iff.mpr h,hd.trans_lt (by norm_num),w,?_,rfl⟩
  let r : D := ⟨s,mem_adjoin_simple_self k s⟩
  refine ⟨poly (algebraMap k D l) r,(poly_monic _ _).ne_zero,?_⟩
  rw [← Polynomial.eval_map_algebraMap,map_poly,eval_poly,← IsScalarTower.algebraMap_apply k D Ω]
  exact sub_self _

theorem Test.solve [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L)
    (hp : PermutesSeven ρ X) {l : k} {i : Label} (h : Test L (X i) l) :
    SolvableByTower K L := by
  obtain ⟨E,t,hi,w,hw,hn,hv⟩ := h
  have hm : E⟮(X i : Ω)⟯ ≤ stageField L E :=
    adjoin_simple_le_iff.mpr (stageValue L E (X i)).property
  have hd : Drops k E (stageField L E) Ω := by
    refine (drops_iff_step E _).mpr ⟨_,single_parameter hv,fun hh => hn (hh ?_)⟩
    exact ⟨(show k⟮w⟯ ≤ E ⊔ k⟮w⟯ from le_sup_right) (mem_adjoin_simple_self k w),hm hw⟩
  exact ⟨_,t.snoc (solve_of_drop ρ X hp t hi hd),le_sup_right⟩

end Septic.Ninety
