import Septic.HasseNormOrder

/-! Записка 55. §2. Порядок разности двух меток не превосходит порядка определителя Вандермонда. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Ninety
variable {i j : Label}
include hz

theorem derivative_factor (i : Label) :
    fx t t (t^6) (z i) = ∏ j ∈ univ.erase i, (z i-z j) := by
  have hh : univ.erase i = Ioi i ∪ Iio i := by
    ext j
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_Ioi,mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hd : Disjoint (Ioi i) (Iio i) :=
    disjoint_left.mpr fun _ hj hk => (mem_Ioi.mp hj).not_ge (mem_Iio.mp hk).le
  rw [hh,prod_union hd,← difference_product, septic_product hz,
    ← coe_aeval_eq_eval,eval_septic_derivative]

theorem distance_weight (hv : Value w t a) (hij : i ≠ j) :
    placeOrder w.val (z i-z j) ≤ weight w t (z i) := by
  have hn (r) (hr : r ∈ univ.erase i) : z i-z r ≠ 0 :=
    sub_ne_zero.mpr (hz.inj.ne (mem_erase.mp hr).1.symm)
  rw [weight,derivative_factor hz,order_product _ _ hn]
  exact single_le_sum (f:=fun r => placeOrder w.val (z i-z r)) (fun r _ => order_nonneg _
    (w.val.map_sub_le (finite_root (hz.roots i) (finite_value hv))
      (finite_root (hz.roots r) (finite_value hv)))) (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)

theorem distance_delta (hv : Value w t a) (hij : i ≠ j) :
    placeOrder w.val (z i-z j) ≤ placeOrder w.val (delta z) := by
  have hu := distance_weight hz hv hij
  have hh := distance_weight hz hv hij.symm
  rw [placeOrder,← neg_sub,w.val.map_neg] at hh
  have hl : ∑ r ∈ ({i,j} : Finset Label), weight w t (z r) ≤ ∑ r, weight w t (z r) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => weight_nonneg hz hv r
  rw [sum_pair hij,weight_sum hz] at hl
  change placeOrder w.val (z i-z j) ≤ _ at hh
  omega

omit hz in
theorem value_equal (hu : ∀ i, Value w (z i) (u i)) (i j : Label) :
    w.val (z i-z j) < 1 ↔ u i = u j := by
  have hv := vsub (hu i) (hu j)
  unfold Value at hv
  rw [hv.val_lt,map_eq_zero_iff _ (constResidue w).injective,sub_eq_zero]

end Septic.HasseWitt
