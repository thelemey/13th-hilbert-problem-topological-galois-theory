import Septic.QuarticMotionCollision

/-! Записка 62. §3. Четыре ненулевых значения и конечность входов в исходном масштабе. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}

variable [CharZero (Resid V)]

theorem scaled_limit (h : FixedRatios V (fun l => eval (x l) (quartic u v w)) i j)
    (hx : ∀ l, Reduces V (c*x l) (q l)) (he : q i = q j) (hq : Hamilton q)
    (hn : ∃ l, q l ≠ 0) :
    (univ.image q).card = 4 ∧ (∀ l, q l ≠ 0) ∧
    ∃ p : Fin 4 → Resid V, (∀ m, Reduces V (rescale c u v w m) (p m)) ∧ p 0 = 1 := by
  obtain ⟨d,r,_,hr,hr'⟩ := integral_coordinates V (rescale c u v w)
    ⟨0,show (1:M) ≠ 0 from one_ne_zero⟩
  have hh := constant_limit h hx he hr
  have hb := bound_card hh (poly_pos hr')
  obtain ⟨ht,hu⟩ := four_nonzero hq hn (hb.trans (poly_bound r))
  have hs := top_ne (ht ▸ hb : 4 ≤ (poly r).natDegree)
  have hd : Reduces V d (r 0) := by simpa [rescale] using hr 0
  refine ⟨ht,hu,fun m => r m / r 0,fun m => ?_,div_self hs⟩
  have hm := (hr m).div hd hs
  rwa [mul_div_cancel_left₀ _ (hd.ne_zero hs)] at hm

theorem input_limit [CharZero M] (hroot : RootLabels a b z x)
    (h : FixedRatios V (fun l => eval (x l) (quartic u v w)) i j)
    (hx : ∀ l, Reduces V (c*x l) (q l)) (he : q i = q j) (hn : ∃ l, q l ≠ 0) :
    ∃ t : Label → Resid V, (∀ l, Reduces V (x l) (t l)) ∧ t i = t j ∧
      Hamilton t ∧ (∏ l, t l = -1) ∧ (univ.image t).card = 4 ∧ ∀ l, t l ≠ 0 := by
  have hp := input_product hroot
  have hq := ((septic_hamilton hroot).scale c).reduce hx
  obtain ⟨hc,hu,_⟩ := scaled_limit h hx he hq hn
  obtain ⟨e,he',hz⟩ := scale_unit hp hx hu
  let t (l : Label) := q l / e
  have ht (l : Label) : Reduces V (x l) (t l) := by
    have hh := (hx l).div he' hz
    rwa [mul_div_cancel_left₀ _ (he'.ne_zero hz)] at hh
  refine ⟨t,ht,congrArg (· / e) he,(septic_hamilton hroot).reduce ht,?_,?_,
    fun l => div_ne_zero (hu l) hz⟩
  · have hh := prod_red ht
    rw [hp] at hh
    have hv := (Reduces.zero V).sub (Reduces.one V)
    rw [zero_sub,zero_sub] at hv
    exact hh.unique hv
  change (univ.image ((fun y => y / e) ∘ q)).card = 4
  have hinj : Function.Injective (fun y => y / e) := by
    intro y y' heq
    exact (div_mul_cancel₀ y hz).symm.trans ((congrArg (· * e) heq).trans (div_mul_cancel₀ y' hz))
  rw [← image_image,card_image_of_injective _ hinj,hc]

end Septic.QuarticMotion
