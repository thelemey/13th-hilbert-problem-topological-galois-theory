import Septic.QuarticMotionEveryPair
import Septic.QuarticMotionConstants
import Septic.QuarticMotionOrder

/-! Записка 62. §§3,5. Пределы всех десяти координат над исходным полем. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}

open Polynomial

omit [Algebra k M] in
theorem factor_map (r : k →+* M) (t : Label → k) : factor (r ∘ t) = (factor t).map r := by
  rw [factor,factor,← image_image,prod_image r.injective.injOn]
  simp [Polynomial.map_prod]

set_option maxHeartbeats 600000 in
omit [Algebra k M] in
theorem limit_coeffs {u v w : M} (r : k →+* M) (t : Label → k)
    (he : quartic u v w = factor (r ∘ t) - C (∏ y ∈ univ.image (r ∘ t), y)) :
    ∃ p : Fin 3 → k, r (p 0) = u ∧ r (p 1) = v ∧ r (p 2) = w := by
  have hh (i : Fin 4) (hi : 0 < 4-i.val) : r ((factor t).coeff (4-i.val)) = ![1,u,v,w] i := by
    rw [← coeff_map,← factor_map,← poly_coef ![1,u,v,w] i]
    change _ = (quartic u v w).coeff _
    rw [he,coeff_sub,coeff_C,if_neg hi.ne',sub_zero]
  exact ⟨![(factor t).coeff 3,(factor t).coeff 2,(factor t).coeff 1],
    hh 1 (by decide),hh 2 (by decide),hh 3 (by decide)⟩

structure Limits (r : k →+* Resid V) (X : Label → M) (U W Z : M)
    (t : Label → k) (p : Fin 3 → k) : Prop where
  base : OverBase V r
  inputs : ∀ i, Reduces V (X i) (r (t i))
  coeffs : ∀ i, Reduces V (![U,W,Z] i) (r (p i))
  four : (univ.image (r ∘ t)).card = 4
  nonzero : ∀ i, r (t i) ≠ 0
  equation : quartic (r (p 0)) (r (p 1)) (r (p 2)) =
    factor (r ∘ t) - C (∏ y ∈ univ.image (r ∘ t), y)

theorem data_over_base [IsAlgClosed k] [CharZero (Resid V)] (hr : OverBase V r)
    {q : Label → Resid V} (hx : ∀ l, Reduces V (X l) (q l))
    (hH : Hamilton q) (hp : ∏ l, q l = -1) (hc : (univ.image q).card = 4)
    (hn : ∀ l, q l ≠ 0) {α β γ : Resid V}
    (hu : Reduces V U α) (hw : Reduces V W β) (hz : Reduces V Z γ)
    (he : quartic α β γ = factor q - C (∏ y ∈ univ.image q, y)) :
    ∃ t p, Limits r X U W Z t p ∧ r ∘ t = q := by
  letI : Algebra k (Resid V) := r.toAlgebra
  obtain ⟨t,ht⟩ := over_closed k hH hp hc.le
  have hh : r ∘ t = q := funext ht
  subst q
  obtain ⟨p,h₀,h₁,h₂⟩ := limit_coeffs r t he
  subst α β γ
  refine ⟨t,p,⟨hr,hx,?_,hc,hn,he⟩,rfl⟩
  intro l
  fin_cases l
  · exact hu
  · exact hw
  exact hz

end Septic.QuarticMotion
