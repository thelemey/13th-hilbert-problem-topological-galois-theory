import Septic.NinetyRatio
import Septic.NinetyMonodromy
import Septic.PlaceInverse

/-! Записка 52. Специализация всех семи меток в одном слое над нулём. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

theorem regular_zero (hs : Value w s 0) (he : f (algebraMap k M l) x = s) :
    w.val x ≤ 1 := by
  by_contra! hh
  have ha := value_iff.mp hs
  rw [map_zero,sub_zero,← he,val_pole w.property hh,map_pow] at ha
  exact ha.not_ge (one_le_pow₀ hh.le)

theorem specialized [Infinite k] (hp : sevenPolynomial z = poly (algebraMap k M l) s)
    (hs : Value w s 0) {u : Label → k} (hu : ∀ i, Value w (z i) (u i)) :
    sevenPolynomial u = poly l 0 := by
  apply Polynomial.funext
  intro r
  have hv := vprod univ fun i => vsub (value_const w r) (hu i)
  have he := congrArg (eval (algebraMap k M r)) hp
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,eval_poly] at he ⊢
  rw [he,← map_f] at hv
  exact unique hv (vsub (value_const w _) hs)

theorem special_fiber [CharZero M] [IsAlgClosed k] [CharZero k]
    (h : CurveField k M) (hs : Transcendental k s)
    (hp : sevenPolynomial z = poly (algebraMap k M l) s) :
    ∃ (w : Place k M) (u : Label → k), (∀ i, Value w (z i) (u i)) ∧
      sevenPolynomial u = poly l 0 := by
  obtain ⟨w,hw⟩ := have_pole h (inverse_transcendental hs)
  have hv : Value w s 0 := by simpa only [inv_inv] using vinv hw
  choose u hu using fun i => value_exists h (regular_zero hv (root hp i))
  exact ⟨w,u,hu,specialized hp hv hu⟩

theorem fiber_card (u : Label → k) (t : k) :
    (univ.filter fun i => u i = t).card = (sevenPolynomial u).rootMultiplicity t := by
  have he : sevenPolynomial u = (((univ : Finset Label).val.map u).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [← count_roots,he,roots_multiset_prod_X_sub_C]
  rw [Multiset.count_map]
  simp only [eq_comm (a:=t)]
  rfl

end Septic.Ninety
