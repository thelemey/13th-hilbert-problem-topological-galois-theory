import Septic.WildApproximation

/-! Записка 56. §3. Отсутствие ветвления вне полюсов, доказанное приближением локального параметра. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
open Polynomial IntermediateField
open scoped IntermediateField
variable {b : K} {z : L}
    (hz : z^17-z = algebraMap K L b) (hg : K⟮z⟯ = ⊤)
variable [CharP L 17]
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

omit [CharP L 17] in
theorem eval_bound (w : Valuation L ℤᵐ⁰) (P : L[X]) :
    ∃ B, 0 < B ∧ ∀ x, w x ≤ 1 → w (P.eval x) ≤ B := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨B,hB,hp⟩ := hp
    obtain ⟨C,_,hq⟩ := hq
    refine ⟨max B C,hB.trans_le (le_max_left _ _),fun x hx => ?_⟩
    rw [eval_add]
    exact w.map_add_le ((hp x hx).trans (le_max_left _ _)) ((hq x hx).trans (le_max_right _ _))
  | monomial n a =>
    refine ⟨max 1 (w a),zero_lt_one.trans_le (le_max_left _ _),fun x hx => ?_⟩
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le' hx) zero_le').trans
      (by rw [mul_one];exact le_max_right _ _)

include hz hg

theorem same_value (hz' : w z ≤ 1) (ha : ∃ a : K, w (z - algebraMap K L a) < 1)
    {x : L} (hx : x ≠ 0) : ∃ a : K, w (algebraMap K L a) = w x := by
  have hx' : x ∈ K⟮z⟯.toSubalgebra := show x ∈ K⟮z⟯ by rw [hg];trivial
  rw [adjoin_simple_toSubalgebra_of_integral (step_integral hz),
    Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨P,hP⟩ := hx'
  let Q := P.map (algebraMap K L)
  obtain ⟨D,hD⟩ := (show X - C z ∣ Q - C (Q.eval z) from X_sub_C_dvd_sub_C_eval)
  obtain ⟨B,hB,he⟩ := eval_bound w D
  have ht := div_pos (lt_of_le_of_ne (WithZero.zero_le _) (val_ne_zero w hx).symm) hB
  obtain ⟨a,ha⟩ := approximate hz ha (lt_min zero_lt_one ht)
  let u := algebraMap K L a
  rw [w.map_sub_swap,lt_min_iff] at ha
  have hu : w u ≤ 1 := by
    rw [← sub_add_cancel u z]
    exact w.map_add_le ha.1.le hz'
  have hc : Q.eval z = x := (eval_map_algebraMap ..).trans hP
  have hm : Q.eval u = algebraMap K L (P.eval a) := by
    unfold Q u
    rw [eval_map,eval₂_at_apply]
  refine ⟨P.eval a,w.map_eq_of_sub_lt ?_⟩
  rw [← hm,← hc,← eval_C (x:=u) (a:=Q.eval z),← eval_sub,hD,eval_mul,eval_sub,eval_X,
    eval_C,map_mul,hc,eval_C]
  exact (mul_le_mul_of_nonneg_left (he u hu) zero_le').trans_lt ((lt_div_iff₀ hB).mp ha.2)

variable [IsScalarTower k K L] [IsAlgClosed k]

theorem unramified (H : CurveField k L) (hv : CurvePlace k v) (hw : CurvePlace k w)
    (ha : AbovePlace v w) (hb : v b ≤ 1) : ramIndex v w = 1 := by
  have hz' : w z ≤ 1 := le_of_not_gt fun h =>
    (step_pole hz |>.mp h).not_ge ((show OverValuation v (w.comap (algebraMap K L)) from ha).integral b hb)
  obtain ⟨a,ha'⟩ := H.residue hw hz'
  rw [IsScalarTower.algebraMap_apply k K L] at ha'
  obtain ⟨c,hc⟩ := same_value hz hg hz' ⟨_,ha'⟩ hw.parameter.1
  have hn : c ≠ 0 := by
    intro he
    rw [he,map_zero,map_zero] at hc
    exact val_ne_zero w hw.parameter.1 hc.symm
  have hh : placeOrder w (algebraMap K L c) = 1 := by
    rw [placeOrder,hc]
    exact hw.parameter.2
  rw [ha.order hv hn] at hh
  have he := Int.eq_one_of_dvd_one (ha.pos hv).le (show ramIndex v w ∣ 1 from ⟨_,hh.symm⟩)
  exact he

end Septic.Wild
