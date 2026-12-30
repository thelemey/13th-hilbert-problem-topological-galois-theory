import Septic.QuarticMotionPolynomialJet
import Septic.QuarticMotionBlockSums

/-! Записка 62. §5. Исчезновение первых приращений всех симметрических многочленов. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
open MvPolynomial

omit [Field k] in
theorem swap_unchanged (t : Label → k) {i j : Label} (he : t i = t j) :
    t ∘ Equiv.swap i j = t := by
  funext l
  by_cases hi : l = i
  · simp [hi,he]
  by_cases hj : l = j
  · simp [hj,he]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem same_partial (P : MvPolynomial Label k)
    (hp : ∀ i j, rename (Equiv.swap i j) P = P) {i j : Label} (he : t i = t j) :
    eval t (pderiv i P) = eval t (pderiv j P) := by
  have hh := congrArg (eval t) (pderiv_rename (Equiv.swap i j).injective i P)
  rwa [hp,Equiv.swap_apply_left,eval_rename,swap_unchanged t he,eq_comm] at hh

theorem block_pairing {q : Label → k} {e w : Label → k} (h : BlockSums q e)
    (hw : ∀ i j, q i = q j → w i = w j) : ∑ i, e i * w i = 0 := by
  have hm : ∀ i ∈ (univ : Finset Label), q i ∈ univ.image q :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_eq_zero
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  rw [← zero_mul (w j),← h (q j),sum_mul]
  exact sum_congr rfl fun i hi => by rw [hw i j (mem_filter.mp hi).2]

theorem symmetric_jet (hr : OverBase V r) (h : ∀ i, Jet r c (X i) (t i) (d i))
    (hb : BlockSums (r ∘ t) d) (P : MvPolynomial Label k)
    (hp : ∀ i j, rename (Equiv.swap i j) P = P) :
    Jet r c (aeval X P) (eval t P) 0 := by
  have he : differential r t d P = 0 := by
    apply block_pairing hb (w:=fun i => r (eval t (pderiv i P)))
    intro i j hij
    exact congrArg r (same_partial P hp (r.injective hij))
  rw [← he]
  exact Jet.polynomial hr h P

end Septic.QuarticMotion
