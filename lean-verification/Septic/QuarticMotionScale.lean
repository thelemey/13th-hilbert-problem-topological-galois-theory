import Septic.QuarticMotionFour
import Septic.IntegralCoordinates

/-! Записка 62. §3. Масштаб, приводящий все входы к единицам, сам обратим в кольце нормирования. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}

theorem prod_red (h : ∀ i, Reduces V (x i) (q i)) :
    Reduces V (∏ i, x i) (∏ i, q i) := by
  choose t ht hr using h
  exact ⟨∏ i, t i,by simp only [map_prod,ht],by simp only [map_prod,hr]⟩

theorem red_mem {x : M} (h : x ∈ V) : ∃ t, Reduces V x t :=
  ⟨_,⟨x,h⟩,rfl,rfl⟩

theorem power_unit {x : M} {v : Resid V} (h : Reduces V (x^7) v) (hv : v ≠ 0) :
    ∃ t, Reduces V x t ∧ t ≠ 0 := by
  have unit_if {y : M} {z : Resid V} (hy : y ∈ V) (hr : Reduces V (y^7) z) (hz : z ≠ 0) :
      ∃ t, Reduces V y t ∧ t ≠ 0 := by
    obtain ⟨t,ht⟩ := red_mem hy
    exact ⟨t,ht,fun he => hz (hr.unique (by simpa [he] using ht.pow 7))⟩
  rcases V.mem_or_inv_mem x with hh|hh
  · exact unit_if hh h hv
  have hu := h.inv hv
  rw [← inv_pow] at hu
  obtain ⟨t,ht,ht'⟩ := unit_if hh hu (inv_ne_zero hv)
  have he := ht.inv ht'
  rw [inv_inv] at he
  exact ⟨_,he,inv_ne_zero ht'⟩

theorem scale_unit (hp : ∏ i, x i = -1)
    (h : ∀ i, Reduces V (c*x i) (q i)) (hn : ∀ i, q i ≠ 0) :
    ∃ t, Reduces V c t ∧ t ≠ 0 := by
  have hh := prod_red (x:=fun i => c*x i) h
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hp,mul_neg_one] at hh
  have he := (Reduces.zero V).sub hh
  rw [zero_sub,neg_neg,zero_sub] at he
  exact power_unit he (neg_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => hn i))

theorem input_product {a b c : M} (hx : RootLabels a b c x) : ∏ i, x i = -1 := by
  have he := congrArg (eval 0) (septic_product hx)
  simp [sevenPolynomial,pointsPolynomial,eval_prod,prod_neg,septic,Label] at he
  norm_num at he
  exact neg_eq_iff_eq_neg.mp he

end Septic.QuarticMotion
