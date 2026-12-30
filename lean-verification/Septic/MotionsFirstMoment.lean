import Septic.MotionsExtend
import Septic.PriceMomentSeven
import Septic.ProjectorCriterion

/-! Записка 61. §7. Первый ненулевой центрированный момент имеет порядок от двух до шести. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {i j : Label} {n : ℕ} {u : M}

theorem algebraic_bound {d : ℕ} (ht : Algebra.trdeg k D ≤ d)
    (hy : ∀ i, IsAlgebraic D (y i)) : rank k y ≤ d := by
  let T := algebraicClosure D M
  letI : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr (algebraMap D T).injective
  have he : Algebra.trdeg k (T.restrictScalars k) ≤ d := by
    change Algebra.trdeg k T ≤ d
    rw [← trdeg_add_eq k D,trdeg_eq_zero (R:=D),add_zero]
    exact ht
  exact in_field he (fun i => mem_algebraicClosure_iff.mpr (hy i))

noncomputable def moment (y : Label → M) (n : ℕ) := ∑ i, centerSeven y i ^ n

theorem zero_six [CharZero M] (k : Type) [Field k] [Algebra k M] (hi : Function.Injective y)
    (hz : Cost.Moments 6 (centerSeven y)) (i j : Label) : affRank k y i j = 0 := by
  obtain ⟨l,hl⟩ : ∃ l, centerSeven y l ≠ 0 := by
    by_contra! h
    exact (by decide : (0:Label) ≠ 1) (centerSeven_injective hi ((h _).trans (h _).symm))
  let T := algebraicClosure k M
  have ht : Algebra.trdeg k T ≤ (0:ℕ) := by rw [trdeg_eq_zero,Nat.cast_zero]
  have hm (r : Label) : centerSeven y r / centerSeven y l ∈ T :=
    mem_algebraicClosure_iff.mpr (Price.power_constant hz _ _ hl)
  apply Nat.eq_zero_of_le_zero
  apply in_field ht
  intro r
  have he (v : Label) : centerSeven y v / centerSeven y l - centerSeven y i / centerSeven y l =
      (y v - y i) / centerSeven y l := by
    rw [← sub_div]
    simp only [centerSeven,sub_sub_sub_cancel_right]
  have hh := div_mem (sub_mem (hm r) (hm i)) (sub_mem (hm j) (hm i))
  rwa [he,he,div_div_div_cancel_right₀ hl] at hh

theorem first_moment [CharZero M] (hi : Function.Injective y) (ha : 0 < affRank k y i j) :
    ∃ n : ℕ, 2 ≤ n ∧ n < 7 ∧ moment y n ≠ 0 ∧ ∀ r, 0 < r → r < n → moment y r = 0 := by
  have hex : ∃ n : ℕ, 0 < n ∧ n < 7 ∧ moment y n ≠ 0 := by
    by_contra! h
    have hz : Cost.Moments 6 (centerSeven y) := fun r => h (r.val+1) (by omega) (by omega)
    exact ha.ne' (zero_six k hi hz i j)
  obtain ⟨hp,hl,hn⟩ := Nat.find_spec hex
  have hh : Nat.find hex ≠ 1 := by
    intro he
    rw [he,moment] at hn
    simp only [pow_one,centerSeven_sum] at hn
    exact hn rfl
  refine ⟨Nat.find hex,by omega,hl,hn,?_⟩
  intro r hr hr'
  by_contra he
  exact Nat.find_min hex hr' ⟨hr,by omega,he⟩

end Septic.Motions
