import Septic.QuarticMotionAverages

/-! Записка 62. §5. Каноническое разложение на блоковые средние и отклонения от них. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}

noncomputable def innerPart (q : Label → M) : (Label → M) →ₗ[M] (Label → M) :=
  LinearMap.id - (repeatBlocks q).comp (means q)

theorem split_apply (q y : Label → M) : innerPart q y + repeatBlocks q (means q y) = y :=
  sub_add_cancel _ _

omit [Field M] in
theorem block_card (hc : (univ.image q).card = 4) : Fintype.card (Blocks q) = 4 :=
  (Fintype.card_coe _).trans hc

variable [CharZero M]

theorem inner_balanced (q y : Label → M) : BlockSums q (innerPart q y) := by
  apply zero_means.mp
  change means q (y - repeatBlocks q (means q y)) = 0
  rw [map_sub,means_repeat,sub_self]

theorem inner_repeat (q : Label → M) (z : Blocks q → M) : innerPart q (repeatBlocks q z) = 0 := by
  change repeatBlocks q z - repeatBlocks q (means q (repeatBlocks q z)) = 0
  rw [means_repeat,sub_self]

theorem inner_fixed (h : BlockSums q y) : innerPart q y = y := by
  change y - repeatBlocks q (means q y) = y
  rw [zero_means.mpr h,map_zero,sub_zero]

theorem split_unique (h : BlockSums q d) {z : Blocks q → M} (he : y = d + repeatBlocks q z) :
    innerPart q y = d ∧ means q y = z := by
  rw [he,map_add,inner_fixed h,inner_repeat,add_zero,map_add,zero_means.mpr h,means_repeat,zero_add]
  exact ⟨rfl,rfl⟩

theorem inner_dimension (hc : (univ.image q).card = 4) :
    finrank M (LinearMap.ker (means q)) = 3 := by
  have he := (means q).finrank_range_add_finrank_ker
  have hs : Function.Surjective (means q) := fun z => ⟨_,means_repeat q z⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,block_card hc,finrank_pi,
    Fintype.card_fin] at he
  omega

theorem inner_range (q : Label → M) : LinearMap.range (innerPart q) = LinearMap.ker (means q) := by
  ext y
  rw [LinearMap.mem_ker,zero_means]
  exact ⟨by rintro ⟨u,rfl⟩;exact inner_balanced q u,fun h => ⟨y,inner_fixed h⟩⟩

end Septic.QuarticMotion
