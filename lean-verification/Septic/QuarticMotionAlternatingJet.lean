import Septic.QuarticMotionSymmetric
import Septic.VandermondeSign

/-! Записка 62. §5. Исчезновение градиента знакопеременного многочлена в точке с четырьмя значениями. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
open MvPolynomial

omit [Algebra k M] in
theorem spare_pair (hc : (univ.image (r ∘ t)).card = 4) (l : Label) :
    ∃ i j : Label, i ≠ j ∧ l ≠ i ∧ l ≠ j ∧ t i = t j := by
  have hh : (univ.image (r ∘ t)).card < (univ.erase l).card := by
    rw [hc,card_erase_of_mem (mem_univ l),card_univ,Fintype.card_fin]
    decide
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh
    (f:=r ∘ t) (fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact ⟨i,j,hij,(mem_erase.mp hi).1.symm,(mem_erase.mp hj).1.symm,r.injective he⟩

theorem alternating_jet [CharZero k] (hr : OverBase V r)
    (h : ∀ i, Jet r c (X i) (t i) (d i)) (hc : (univ.image (r ∘ t)).card = 4)
    (P : MvPolynomial Label k) (hp : ∀ i j, i ≠ j → rename (Equiv.swap i j) P = -P) :
    Jet r c (aeval X P) 0 0 := by
  have he : eval t P = 0 := by
    obtain ⟨i,j,hij,_,_,ht⟩ := spare_pair hc 0
    have hh := congrArg (eval t) (hp i j hij)
    rw [eval_rename,swap_unchanged t ht,map_neg] at hh
    exact (mul_eq_zero.mp (show (2:k)*eval t P = 0 by linear_combination hh)).resolve_left
      (by norm_num)
  have hd : differential r t d P = 0 := by
    apply sum_eq_zero
    intro l _
    obtain ⟨i,j,hij,hi,hj,ht⟩ := spare_pair hc l
    have hh := congrArg (eval t) (pderiv_rename (Equiv.swap i j).injective l P)
    rw [hp i j hij,Equiv.swap_apply_of_ne_of_ne hi hj,map_neg,map_neg,
      eval_rename,swap_unchanged t ht] at hh
    have hz : (2:k) * eval t (pderiv l P) = 0 := by linear_combination -hh
    rw [(mul_eq_zero.mp hz).resolve_left (by norm_num),map_zero,mul_zero]
  have hh := Jet.polynomial hr h P
  rwa [hd,he] at hh

end Septic.QuarticMotion
