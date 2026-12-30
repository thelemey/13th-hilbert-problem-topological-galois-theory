import Septic.QuarticMotionInputs
import Septic.QuarticMotionConstants

/-! Записка 62. §3. Лемма 3 для произвольного кольца нормирования с неразрушенными отношениями выходов. -/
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

theorem output_limit (h : FixedRatios V (fun l => eval (x l) (quartic u v w)) i j)
    (hx : ∀ l, Reduces V (x l) (q l)) (he : q i = q j) (hq : Hamilton q)
    (hn : ∃ l, q l ≠ 0) :
    ∃ r s t : Resid V, Reduces V u r ∧ Reduces V v s ∧ Reduces V w t ∧
      quartic r s t = factor q - C (∏ y ∈ univ.image q, y) := by
  have hh (l) : Reduces V (1 * x l) (q l) := by rw [one_mul]; exact hx l
  obtain ⟨hc,_,b,hb,_⟩ := scaled_limit h hh he hq hn
  have hr : Reduces V u (b 1) := by simpa [rescale] using hb 1
  have hs : Reduces V v (b 2) := by simpa [rescale] using hb 2
  have ht : Reduces V w (b 3) := by simpa [rescale] using hb 3
  have hg (l) : Reduces V (eval (x l) (quartic u v w)) (eval (q l) (quartic (b 1) (b 2) (b 3))) := by
    apply reduce_poly _ (hx l)
    intro m
    fin_cases m
    · exact Reduces.one _
    · exact hr
    · exact hs
    · exact ht
  have ha := h.reduce (q:=fun l => eval (q l) (quartic (b 1) (b 2) (b 3))) hg
    (congrArg (fun y => eval y (quartic (b 1) (b 2) (b 3))) he)
  exact ⟨_,_,_,hr,hs,ht,limit_formula _ _ _ _ _ ha hc⟩

theorem lemma_three [CharZero M] (hroot : RootLabels a b z x)
    (h : FixedRatios V (fun l => eval (x l) (quartic u v w)) i j)
    (hx : ∀ l, Reduces V (c*x l) (q l)) (he : q i = q j) (hn : ∃ l, q l ≠ 0) :
    ∃ (y : Label → Resid V) (r s t : Resid V),
      (∀ l, Reduces V (x l) (y l)) ∧ y i = y j ∧ (univ.image y).card = 4 ∧
      (∀ l, y l ≠ 0) ∧ (∀ l, IsAlgebraic ℚ (y l)) ∧
      Reduces V u r ∧ Reduces V v s ∧ Reduces V w t ∧
      quartic r s t = factor y - C (∏ p ∈ univ.image y, p) := by
  obtain ⟨y,hy,hy',hq,hp,hc,hu⟩ := input_limit hroot h hx he hn
  obtain ⟨r,s,t,hr,hs,ht,hf⟩ := output_limit h hy hy' hq ⟨i,hu i⟩
  exact ⟨y,r,s,t,hy,hy',hc,hu,over_rat hq hp hc.le,hr,hs,ht,hf⟩

end Septic.QuarticMotion
