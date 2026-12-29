import Septic.HasseBranchPoint
import Septic.HasseInertia
import Septic.NormCombination

/-! Записка 55. §2. При поперечном пересечении с вертикалью кратность корня ограничена индексом ветвления. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Ninety

theorem vertical_order (hv : Value w t a) (hn : t - algebraMap k M a ≠ 0)
    (hb : (vertical b).rootMultiplicity a = 1) :
    placeOrder w.val (Septic.f t t (t^6) (algebraMap k M b)) =
      placeOrder w.val (t-algebraMap k M a) := by
  have hp : vertical b ≠ 0 := by
    intro he
    simp [he] at hb
  have hh := eval_order hv hn (vertical b) hp
  rw [hb,Nat.cast_one,one_mul] at hh
  simpa only [vertical,map_add,map_pow,map_mul,map_one,aeval_C,
    aeval_X,Septic.f] using hh

variable [CharP M 17] [IsAlgClosed k]
include h ht hz

theorem collision_bound (hv : Value w t a) (hb : (vertical b).rootMultiplicity a = 1)
    (hu : ∀ i, Value w (z i) (u i)) (he : sevenPolynomial u = family a) :
    ((family a).rootMultiplicity b : ℤ) ≤ placeOrder w.val (t-algebraMap k M a) := by
  let c := algebraMap k M b
  let S := univ.filter (fun i => u i = b)
  have hn : t - algebraMap k M a ≠ 0 := sub_ne_zero.mpr fun hh =>
    ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) a)
  have hx (i) : c-z i ≠ 0 := sub_ne_zero.mpr fun hh =>
    root_moves (hz.roots i) h ht (hh ▸ isAlgebraic_algebraMap (A:=M) b)
  have hp : (∏ i, (c-z i)) = Septic.f t t (t^6) c := by
    have hh := congrArg (eval c) (septic_product hz)
    simpa [sevenPolynomial,pointsPolynomial,eval_prod,septic,Septic.f] using hh
  have hl (i) (hi : i ∈ S) : (1:ℤ) ≤ placeOrder w.val (c-z i) := by
    apply (order_pos _ (hx i)).mpr
    rw [← neg_sub,w.val.map_neg]
    have hi' := (mem_filter.mp hi).2
    exact value_iff.mp (hi' ▸ hu i : Value w (z i) b)
  have ho (i) : 0 ≤ placeOrder w.val (c-z i) :=
    order_nonneg _ (w.val.map_sub_le (w.property.2 b) (finite_value (hu i)))
  calc
    _ = ∑ _i ∈ S, (1:ℤ) := by simp [S,fiber_card,he]
    _ ≤ ∑ i ∈ S, placeOrder w.val (c-z i) := sum_le_sum hl
    _ ≤ ∑ i, placeOrder w.val (c-z i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => ho i
    _ = _ := by
      rw [← order_product univ (fun i => c-z i) (fun i _ => hx i),hp]
      exact vertical_order hv hn hb

theorem nontrivial_inertia [IsGalois k⟮t⟯ M] [CharP k 17] (hv : Value w t (-6:k)) :
    ∃ σ : inertia k⟮t⟯ w, σ ≠ 1 := by
  obtain ⟨u,hu,he⟩ := reduction hz h hv
  have hl := (collision_bound h ht hz hv (transverse k) hu he).trans (finite_bound h ht hv)
  rw [double_root] at hl
  by_contra! hh
  have hc : Nat.card (inertia k⟮t⟯ w) = 1 := Nat.card_eq_one_iff_exists.mpr ⟨1,hh⟩
  omega

end Septic.HasseWitt
