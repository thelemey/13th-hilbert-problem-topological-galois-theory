import Septic.HasseWeight
import Septic.HasseNormOrder
import Septic.HasseCover

/-! Записка 55. §2. Во всяком конечном слое не больше двух меток могут встретиться с другими. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)
variable [CharP k 17] [IsAlgClosed k] (m : Cover k t z)

noncomputable def repeated (a : k) (u : Label → k) :=
  univ.filter (fun i => 1 < (family a).rootMultiplicity (u i))

include m

omit [IsAlgClosed k] in
theorem Cover.weight_bound (hv : Value w t a) :
    (∑ i, weight w t (z i)) ≤ placeOrder w.val (t-algebraMap k M a) := by
  rw [order_identity m.trans m.roots hv]
  have hp := (order_pos _ (shift_ne m.trans a)).mpr (value_iff.mp hv)
  exact mul_le_of_le_one_left hp.le (by
    exact_mod_cast rootMultiplicity_le_one_of_separable (disc_separable k) a)

theorem Cover.repeated_bound (hv : Value w t a) (hu : ∀ i, Value w (z i) (u i)) :
    (repeated a u).card ≤ 2 := by
  letI := charP_of_injective_algebraMap' k M 17
  let e := placeOrder w.val (t-algebraMap k M a)
  have he : 0 < e := (order_pos _ (shift_ne m.trans a)).mpr (value_iff.mp hv)
  have hb (i : Label) (hi : i ∈ repeated a u) : e ≤ 2*weight w t (z i) :=
    half_index m.trans hv (hu i) (m.roots.roots i)
      (root_moves (m.roots.roots i) m.properties.1 m.trans) (derivative_nonzero m.roots i)
      (mem_filter.mp hi).2
  have hh : ((repeated a u).card : ℤ)*e ≤ 2*e := calc
    _ = ∑ _i ∈ repeated a u, e := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ repeated a u, 2*weight w t (z i) := sum_le_sum hb
    _ ≤ ∑ i, 2*weight w t (z i) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) fun i _ _ => mul_nonneg (by decide) (weight_nonneg m.roots hv i)
    _ ≤ _ := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left (m.weight_bound hv) (by decide)
  exact_mod_cast le_of_mul_le_mul_right hh he

open Equiv Ninety

theorem Cover.support_bound (hv : Value w t a) (hu : ∀ i, Value w (z i) (u i))
    (he : sevenPolynomial u = family a) (g : inertia k⟮t⟯ w)
    (p : Perm Label) (hp : ∀ i, g.val (z i) = z (p i)) :
    p.support ⊆ repeated a u ∧ p.support.card ≤ 2 := by
  have hs (i : Label) : u (p i) = u i := by
    have hh := same_value g (hu i)
    rw [hp] at hh
    exact Ninety.unique (hu _) hh
  have hl : p.support ⊆ repeated a u := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,moved_multiple he hs (Perm.mem_support.mp hi)⟩
  exact ⟨hl,(card_le_card hl).trans (m.repeated_bound hv hu)⟩

end Septic.HasseWitt
