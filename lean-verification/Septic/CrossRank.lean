import Septic.Theta
import Septic.CurveCriterion

/-! Записка 43, §1. Ранг семёрки как степень трансцендентности
поля двойных отношений. -/
namespace Septic
open IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

noncomputable abbrev crossRank (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  Algebra.trdeg k (crossField k y)

theorem crossRank_le (k : Type) [Field k] [Algebra k M] (y : Label → M) :
    crossRank k y ≤ Algebra.trdeg k M :=
  trdeg_le_of_injective (crossField k y).val (crossField k y).val.injective

theorem crossRank_pos [IsAlgClosed k] (r : Realizes k y) (hi : Function.Injective y) :
    1 ≤ crossRank k y := by
  rw [Cardinal.one_le_iff_ne_zero]
  intro hz
  let D := crossField k y
  letI : Algebra.IsAlgebraic k D := trdeg_eq_zero_iff.mp hz
  have he := eq_bot_of_isAlgClosed_of_isAlgebraic D
  apply normalized_outside r hi
  rw [← he]
  exact subset_adjoin k _ (Set.mem_range_self 3)

theorem crossRank_three [CharZero M] (r : Realizes k y) (hi : Function.Injective y)
    (ht : Algebra.trdeg k M = 3) : crossRank k y = 3 ↔ theta k y ≠ 0 := by
  rw [ne_eq,theta_zero_iff r hi,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm ((crossRank_le k y).trans ht.le) h⟩

theorem crossRank_curve [IsAlgClosed k] (r : Realizes k y) (hi : Function.Injective y)
    (D : IntermediateField k M) (hd : Algebra.trdeg k D = 1) (hy : ∀ i, y i ∈ D) :
    crossRank k y = 1 := by
  have hl : crossField k y ≤ D := (crossField_le k y).trans
    (adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact hy i))
  exact le_antisymm ((trdeg_le_of_injective (inclusion hl) (inclusion hl).injective).trans
    hd.le) (crossRank_pos r hi)

theorem curve_of_rank_one {E : Type} [Field E] [Algebra k E] [Algebra E M]
    [IsScalarTower k E M] [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M))
    (hy : PermutesSeven π y) (hi : Function.Injective y) (h : crossRank k y = 1) :
    CurveAt k π :=
  ⟨crossField k y,h,cross_stable π hy hi,cross_faithful π hy hi⟩

end Septic
