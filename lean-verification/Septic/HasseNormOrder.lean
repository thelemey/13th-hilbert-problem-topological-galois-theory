import Septic.HasseDiscriminant
import Septic.HasseSquarefree
import Septic.HassePermuting
import Septic.NormCombination

/-! Записка 55. §2. Порядок нормы производной равен индексу ветвления в нуле дискриминанта и нулю в остальных конечных слоях. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

theorem evaluate_disc (k : Type) [Field k] [Algebra k M] (t : M) :
    aeval t (disc (X:k[X])) = disc t := by
  simp only [disc,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,aeval_X]

noncomputable def weight (w : Place k M) (t x : M) := placeOrder w.val (fx t t (t^6) x)

include hz

theorem norm_product :
    (∏ i, fx t t (t^6) (z i)) = -(delta z)^2 := by
  have he := Ninety.derivative_product z
  simpa only [septic_product hz,← coe_aeval_eq_eval,eval_septic_derivative] using he

theorem derivative_nonzero (i : Label) : fx t t (t^6) (z i) ≠ 0 := by
  have hn : (∏ j, fx t t (t^6) (z j)) ≠ 0 := by
    rw [norm_product hz]
    exact neg_ne_zero.mpr (pow_ne_zero _ (delta_ne_zero hz.inj))
  exact prod_ne_zero_iff.mp hn i (mem_univ i)

theorem weight_nonneg (hv : Value w t a) (i : Label) : 0 ≤ weight w t (z i) := by
  let T : w.val.valuationSubring := ⟨t,finite_value hv⟩
  let Y : w.val.valuationSubring := ⟨z i,finite_root (hz.roots i) (finite_value hv)⟩
  exact order_nonneg _ (7*Y^6+3*T*Y^2+2*T*Y+T^6).property

theorem weight_sum (w : Place k M) :
    (∑ i, weight w t (z i)) = 2*placeOrder w.val (delta z) := by
  unfold weight
  rw [← order_product univ (fun j => fx t t (t^6) (z j))
      (fun i _ => derivative_nonzero hz i),norm_product hz,← order_square _ (delta_ne_zero hz.inj),
      placeOrder,placeOrder,w.val.map_neg]

include ht

theorem disc_identity [CharP M 17] : delta z ^ 2 = disc t := by
  have hn : (4:M) ≠ 0 := by
    exact_mod_cast (show (↑(4:ℕ) : M) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  have ht' : t ≠ 0 := by rintro rfl;exact ht isAlgebraic_zero
  exact discriminant (septic_product hz) (mul_ne_zero hn ht')

theorem order_identity [CharP k 17] (hv : Value w t a) :
    (∑ i, weight w t (z i)) = ((disc (X:k[X])).rootMultiplicity a : ℤ) *
      placeOrder w.val (t-algebraMap k M a) := by
  letI := charP_of_injective_algebraMap' k M 17
  have hn : t - algebraMap k M a ≠ 0 := sub_ne_zero.mpr fun hh =>
    ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) a)
  rw [weight_sum hz,← order_square _ (delta_ne_zero hz.inj),
    disc_identity ht hz,← evaluate_disc k t]
  exact Ninety.eval_order hv hn _ (disc_separable k).ne_zero

end Septic.HasseWitt
