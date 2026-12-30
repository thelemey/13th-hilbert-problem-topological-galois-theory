import Septic.HasseChangeBasis
import Septic.CostPlaneExists

/-! Записка 60. §4. Поле направлений в точке специализации и трансцендентный параметр поперёк исключительного дивизора. -/
namespace Septic.Cost
open IntermediateField
open scoped Classical IntermediateField
variable {k M I : Type} [Field k] [Field M] [Algebra k M] {x : I → M} {c : I → k} {a : I}

noncomputable def offset (x : I → M) (c : I → k) (i : I) := x i - algebraMap k M (c i)

noncomputable def direction (x : I → M) (c : I → k) (a i : I) := offset x c i / offset x c a

noncomputable def directions (x : I → M) (c : I → k) (a : I) :=
  adjoin k (Set.range (direction x c a))

theorem offset_ne (hi : AlgebraicIndependent k x) (c : I → k) (a : I) :
    offset x c a ≠ 0 := by
  intro h
  have he : x a = algebraMap k M (c a) := sub_eq_zero.mp h
  exact hi.transcendental a (he.symm ▸ isAlgebraic_algebraMap (c a))

theorem from_direction (hi : AlgebraicIndependent k x) (c : I → k) (a i : I) :
    direction x c a i * offset x c a + algebraMap k M (c i) = x i := by
  rw [direction,div_mul_cancel₀ _ (offset_ne hi c a),offset,sub_add_cancel]

theorem direction_mem (x : I → M) (c : I → k) (a i : I) :
    direction x c a i ∈ directions x c a := subset_adjoin k _ (Set.mem_range_self i)

theorem offset_transcendental [Finite I] (hi : AlgebraicIndependent k x) (c : I → k) (a : I) :
    Transcendental (directions x c a) (offset x c a) := by
  let y (i : I) := if i = a then offset x c a else direction x c a i
  have he : y a = offset x c a := if_pos rfl
  have ha : AlgebraicIndependent k y := by
    apply HasseWitt.independent_generators hi
    let B := adjoin k (Set.range y)
    have hy (i) : y i ∈ B := subset_adjoin k _ (Set.mem_range_self i)
    have ht : offset x c a ∈ B := he ▸ hy a
    intro i
    have hu : direction x c a i ∈ B := by
      by_cases h : i = a
      · subst i
        rw [direction,div_self (offset_ne hi c a)]
        exact B.one_mem
      simpa only [y,if_neg h] using hy i
    rw [← from_direction hi c a i]
    exact B.add_mem (B.mul_mem hu ht) (B.algebraMap_mem _)
  have hB : directions x c a = adjoin k (y '' {a}ᶜ) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : i = a
      · subst i
        rw [direction,div_self (offset_ne hi c a)]
        exact one_mem _
      exact subset_adjoin k _ ⟨i,h,if_neg h⟩
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,hi',rfl⟩
    rw [show y i = direction x c a i from if_neg hi']
    exact direction_mem _ _ _ _
  rw [hB,← he]
  exact IntermediateField.transcendental_adjoin_iff.mpr (ha.transcendental_adjoin (by simp))

end Septic.Cost
