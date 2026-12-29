import Septic.NinetyPolynomial
import Septic.IntegralCoordinates

/-! Записка 54. §3. Масштабирование семёрки над произвольным кольцом нормирования. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety IsLocalRing
open scoped Classical
variable {M : Type} [Field M] {V : ValuationSubring M}
    {w : Label → M} {z : Label → Resid V} {l s c : M} {b t a : Resid V}

def scaled {R : Type} [Field R] (l c x : R) := x^4*(x-c)^2*(x-c*l)

theorem scaled_mul (l c x : M) : scaled l c (c*x) = c^7 * Ninety.f l x := by
  unfold scaled Ninety.f
  ring

theorem scaled_eval (hp : sevenPolynomial w = poly l s) (hc : c ≠ 0) (x : M) :
    ∏ i, (x-c*w i) = scaled l c x - c^7*s := by
  have he := congrArg (eval (x/c)) hp
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,eval_poly] at he
  have hh (i : Label) : x-c*w i = c*(x/c-w i) := by
    rw [mul_sub,mul_div_cancel₀ _ hc]
  simp only [hh,prod_mul_distrib,prod_const,card_univ,show Fintype.card Label = 7 from rfl,he]
  have ht := scaled_mul l c (x/c)
  rw [mul_div_cancel₀ _ hc] at ht
  rw [mul_sub,ht]

theorem scaled_root (hp : sevenPolynomial w = poly l s) (hc : c ≠ 0) (i : Label) :
    scaled l c (c*w i) = c^7*s := by
  apply sub_eq_zero.mp
  rw [← scaled_eval hp hc]
  exact prod_eq_zero (mem_univ i) (sub_self _)

theorem reduce_scaled (hl : Reduces V l b) (hc : Reduces V c a)
    {x : M} {v : Resid V} (hx : Reduces V x v) :
    Reduces V (scaled l c x) (scaled b a v) :=
  ((hx.pow 4).mul ((hx.sub hc).pow 2)).mul (hx.sub (hc.mul hl))

theorem prod_reduce {x : Label → M} {u : Label → Resid V} (h : ∀ i, Reduces V (x i) (u i)) :
    Reduces V (∏ i, x i) (∏ i, u i) := by
  choose r hr hs using h
  exact ⟨∏ i, r i,by simp only [map_prod,hr],by simp only [map_prod,hs]⟩

theorem scale_reduction (hp : sevenPolynomial w = poly l s)
    (hl : Reduces V l b) (hc : c ≠ 0) (ha : Reduces V c a)
    (hz : ∀ i, Reduces V (c*w i) (z i)) :
    ∃ t, Reduces V (c^7*s) t ∧ (∀ i, scaled b a (z i) = t) ∧
      ∀ v, ∏ i, (v-z i) = scaled b a v - t := by
  have h (i) := reduce_scaled hl ha (hz i)
  simp only [scaled_root hp hc] at h
  refine ⟨_,h 0,fun i => (h i).unique (h 0),?_⟩
  intro v
  obtain ⟨x,hx⟩ := residue_surjective (R:=V) v
  have hv : Reduces V (V.subtype x) v := ⟨x,rfl,hx⟩
  have hh := prod_reduce (fun i => hv.sub (hz i))
  rw [scaled_eval hp hc] at hh
  exact hh.unique ((reduce_scaled hl ha hv).sub (h 0))

theorem normalized (V : ValuationSubring M) (w : Label → M) :
    ∃ (c : M) (a : Resid V) (z : Label → Resid V), c ≠ 0 ∧ Reduces V c a ∧ (∀ i, Reduces V (c*w i) (z i)) ∧
      (a ≠ 0 ∨ ∃ i, z i ≠ 0) := by
  let x : Option Label → M := fun i => i.elim 1 w
  obtain ⟨c,u,hc,hu,i,hi⟩ := integral_coordinates V x ⟨none,one_ne_zero⟩
  refine ⟨c,u none,fun j => u (some j),hc,?_,fun j => hu (some j),?_⟩
  · have hh : Reduces V (c*1) (u none) := hu none
    rwa [mul_one] at hh
  · cases i with
    | none => exact Or.inl hi
    | some j => exact Or.inr ⟨j,hi⟩

end Septic.Frobenius
