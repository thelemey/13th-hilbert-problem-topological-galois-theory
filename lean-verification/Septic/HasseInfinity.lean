import Septic.HasseCover
import Septic.HasseDistance

/-! Записка 55. §2. Семь различных меток над бесконечностью в координате Y = X/t. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Ninety

def reversedChart (s y : M) := y^7 + s^3*y^3 + s^4*y^2 + y + s^7

include hz in
theorem reversed_product (ht : t ≠ 0) (b : M) :
    (∏ i, (b-z i/t)) = reversedChart t⁻¹ b := by
  have he (i : Label) : b-z i/t = (t*b-z i)/t := by field_simp
  have hh := congrArg (eval (t*b)) (septic_product hz)
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,septic,
    eval_add,eval_mul,eval_pow,eval_one] at hh
  rw [prod_congr rfl fun i _ => he i,prod_div_distrib,prod_const,
    card_univ,show Fintype.card Label = 7 from rfl,hh]
  unfold reversedChart
  field_simp

include hz in
theorem reduction_top [IsAlgClosed k] (h : CurveField k M) (hv : 1 < w.val t) :
    ∃ u : Label → k, (∀ i, Value w (z i/t) (u i)) ∧ sevenPolynomial u = X^7+X := by
  have hn : t ≠ 0 := by intro he; simp [he] at hv
  have hi (i : Label) : w.val (z i/t) ≤ 1 := by
    rw [w.val.map_div,div_le_one₀ (zero_lt_one.trans hv)]
    rcases le_or_gt (w.val (z i)) 1 with hm|hm
    · exact hm.trans hv.le
    exact pole_bound (hz.roots i) hm
  choose u hu using fun i => value_exists h (hi i)
  refine ⟨u,hu,?_⟩
  apply Polynomial.funext
  intro b
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,eval_add,eval_pow]
  have hc := value_const w b
  have hs := vinv hv
  have hp := vprod univ fun i => vsub hc (hu i)
  rw [reversed_product hz hn] at hp
  apply Ninety.unique hp
  have hh := vadd (vadd (vadd (vadd (vpow hc 7) (vmul (vpow hs 3) (vpow hc 3)))
    (vmul (vpow hs 4) (vpow hc 2))) hc) (vpow hs 7)
  simpa [reversedChart] using hh

theorem distinct_top [CharP k 17] (he : sevenPolynomial u = X^7+X) :
    Function.Injective u := by
  intro i j hh
  by_contra hn
  have hm : 1 < (X^7+X:k[X]).rootMultiplicity (u i) := by
    rw [← he,← fiber_card]
    exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,j,
      mem_filter.mpr ⟨mem_univ _,hh.symm⟩,hn⟩
  have hp : (X^7+X:k[X]) ≠ 0 := by
    have hd : (X^7+X:k[X]).natDegree = 7 := by compute_degree!
    intro hz
    simp [hz] at hd
  obtain ⟨ha,hb⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp hm
  simp only [IsRoot,derivative_add,derivative_X_pow,derivative_X,eval_add,eval_pow,eval_X,
    eval_mul,eval_C,eval_one] at ha hb
  norm_num at hb
  have h₆ : (6:k) ≠ 0 := by
    exact_mod_cast (show (↑(6:ℕ) : k) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  have he' : u i = 0 := (mul_eq_zero.mp
    (show 6*u i = 0 by linear_combination 7*ha - u i*hb)).resolve_left h₆
  simp [he'] at hb

end Septic.HasseWitt
