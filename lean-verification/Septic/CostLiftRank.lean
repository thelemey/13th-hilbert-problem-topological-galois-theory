import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Записка 60. §3. Подъёмы образующих в произвольной группе и ранг конечной подгруппы фактора. -/
namespace Septic.Cost
open scoped Classical
variable {Γ T : Type} [Group Γ] [Group T] [Finite T]

theorem lift_rank (N : Subgroup Γ) [N.Normal] {φ : T →* Γ ⧸ N}
    (hi : Function.Injective φ) :
    ∃ (H : Subgroup Γ) (_ : Group.FG H), Group.rank T ≤ Group.rank H := by
  let π := QuotientGroup.mk' N
  choose x hx using fun t => QuotientGroup.mk'_surjective N (φ t)
  let H := Subgroup.closure (Set.range x)
  have he : H.map π = φ.range := by
    unfold H
    rw [MonoidHom.map_closure,← Set.range_comp,show π ∘ x = φ from funext hx,
      ← MonoidHom.coe_range,Subgroup.closure_eq]
  haveI : Finite (Set.range x) := Set.finite_range x
  haveI : Group.FG H := by unfold H; infer_instance
  haveI : Group.FG (H.map π) := Group.fg_of_surjective (π.subgroupMap_surjective H)
  refine ⟨H,inferInstance,?_⟩
  rw [Group.rank_congr (MonoidHom.ofInjective hi),← Subgroup.rank_congr he]
  exact Group.rank_le_of_surjective (π.subgroupMap H) (π.subgroupMap_surjective H)

end Septic.Cost
