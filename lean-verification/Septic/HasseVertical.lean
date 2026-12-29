import Septic.HasseBranching

/-! Записка 55. §2. В точке совпадения двух меток каждая из них отличается от общего вычета на локальный параметр. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)
variable [CharP k 17] [IsAlgClosed k] (m : Cover k t z)

open Ninety
variable {i j : Label}
include m

theorem Cover.root_ne (i : Label) (b : k) : algebraMap k M b - z i ≠ 0 := by
  letI := charP_of_injective_algebraMap' k M 17
  exact sub_ne_zero.mpr fun hh => root_moves (m.roots.roots i) m.properties.1 m.trans
    (hh ▸ isAlgebraic_algebraMap (A:=M) b)

theorem Cover.local_parameter (g : inertia k⟮t⟯ w) (hg : g.val (z i) = z j)
    (hu : Value w (z i) b) (hd : placeOrder w.val (z i-z j) = 1) :
    placeOrder w.val (algebraMap k M b-z i) = 1 ∧
    placeOrder w.val (algebraMap k M b-z j) = 1 := by
  let c := algebraMap k M b
  have hc : g.val c = c := g.val.commutes (⟨c,k⟮t⟯.algebraMap_mem b⟩ : k⟮t⟯)
  have he : w.val (c-z j) = w.val (c-z i) := by
    conv_lhs => rw [← hc,← hg,← map_sub]
    exact invariant g _
  have hn : z i-z j ≠ 0 := by intro hh;simp [placeOrder,hh] at hd
  have hv : w.val (z i-z j) ≤ w.val (c-z i) := by
    simpa only [sub_sub_sub_cancel_left] using
      w.val.map_sub_le he.le (le_refl (w.val (c-z i)))
  have hp := compare_order hn (m.root_ne i b) hv
  have hl := (order_pos _ (m.root_ne i b)).mpr (show w.val (c-z i) < 1 by
    rw [← neg_sub,w.val.map_neg]
    exact value_iff.mp hu)
  have hu' : placeOrder w.val (c-z j) = placeOrder w.val (c-z i) := by
    rw [placeOrder,placeOrder,he]
  have hi : placeOrder w.val (c-z i) = 1 := le_antisymm (hp.trans hd.le) (Int.add_one_le_of_lt hl)
  exact ⟨hi,hu'.trans hi⟩

theorem Cover.vertical_sum (hv : Value w t a) (b : k) :
    (∑ r, placeOrder w.val (algebraMap k M b-z r)) =
      ((vertical b).rootMultiplicity a : ℤ) * placeOrder w.val (t-algebraMap k M a) := by
  let c := algebraMap k M b
  have hp : (∏ i, (c-z i)) = aeval t (vertical b) := by
    have hh := congrArg (eval c) (septic_product m.roots)
    simpa only [sevenPolynomial,pointsPolynomial,eval_prod,septic,vertical,c,
      eval_add,eval_pow,eval_mul,eval_C,eval_X,eval_one,eval_sub,map_pow,map_mul,map_add,
      map_one,aeval_X,aeval_C] using hh
  have hn : vertical b ≠ 0 := by
    intro he
    rw [he,map_zero] at hp
    exact (prod_ne_zero_iff.mpr (fun i _ => m.root_ne i b)) hp
  rw [← order_product _ _ (fun i _ => m.root_ne i b),hp]
  exact eval_order hv (shift_ne m.trans a) _ hn

end Septic.HasseWitt
