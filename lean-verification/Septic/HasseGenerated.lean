import Septic.CoverDegree
import Septic.RootLabels
import Septic.TwoExternal

/-! Записка 55. §2. Поле корня как поле кривой над прямой с выбранным параметром. -/
namespace Septic.HasseWitt
open Finset IntermediateField Module Polynomial
open scoped Classical WithZero IntermediateField
variable {k K M : Type} [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M]
    [Algebra k M] [IsScalarTower k K M] {t : K} {x : M}
    (ht : Transcendental k t) (hg : k⟮t⟯ = ⊤)

include hg

theorem finite_generators {s : Set M} (hs : s.Finite) (he : adjoin K s = ⊤) :
    (⊤ : IntermediateField k M).FG := by
  let j := IsScalarTower.toAlgHom k K M
  let B := insert (j t) s
  let A := adjoin k B
  have hh : j.fieldRange ≤ A := by
    rw [AlgHom.fieldRange_eq_map,← hg,adjoin_map,Set.image_singleton]
    exact adjoin_simple_le_iff.mpr (subset_adjoin k B (Set.mem_insert _ _))
  refine fg_def.mpr ⟨B,hs.insert _,eq_top_iff.mpr fun a _ => ?_⟩
  have ha : a ∈ adjoin K s := by rw [he];trivial
  refine adjoin_induction K (p := fun b _ => b ∈ A) ?_ ?_ ?_ ?_ ?_ ha
  · exact fun b hb => subset_adjoin k B (Set.mem_insert_of_mem _ hb)
  · exact fun b => hh (show j b ∈ j.fieldRange from ⟨b,rfl⟩)
  · exact fun _ _ _ _ => A.add_mem
  · exact fun _ _ => A.inv_mem
  · exact fun _ _ _ _ => A.mul_mem

include ht

theorem generated_curve [FiniteDimensional K M] {s : Set M} (hs : s.Finite)
    (he : adjoin K s = ⊤) : CurveField k M := by
  refine ⟨finite_generators hg hs he,?_⟩
  have ht' : Algebra.trdeg k K = 1 := by
    letI : FiniteDimensional (⊤ : IntermediateField k K) K :=
      FiniteDimensional.of_finrank_pos (by rw [IntermediateField.finrank_top];decide)
    rw [trdeg_step_external ht,hg,trdeg_eq_zero (R:=(⊤ : IntermediateField k K)),add_zero]
  rw [← trdeg_add_eq k K,ht',trdeg_eq_zero (R:=K),add_zero]

theorem root_curve (hi : IsIntegral K x) : CurveField k K⟮x⟯ := by
  let A := K⟮x⟯
  let y : A := ⟨x,mem_adjoin_simple_self K x⟩
  letI : FiniteDimensional K A := adjoin.finiteDimensional hi
  refine generated_curve ht hg (Set.finite_singleton y) ?_
  apply IntermediateField.map_injective A.val
  rw [adjoin_map,Set.image_singleton]
  ext a
  exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩;exact u.property⟩

end Septic.HasseWitt
