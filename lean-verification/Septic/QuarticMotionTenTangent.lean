import Septic.QuarticMotionTenEquations
import Septic.QuarticMotionPolynomialInverse

/-! Записка 62. §6. Обратимость якобиана полной системы в точке совпадения выходов. -/
namespace Septic.QuarticMotion
open Finset MvPolynomial
open scoped Classical
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {J : Ideal A}
variable {q : Label → k} {p : Fin 3 → k} {u : k}

variable [CharZero k]

set_option maxHeartbeats 600000 in
theorem ten_tangent (hn : ∀ i, q i ≠ 0) (hc : (univ.image q).card = 4)
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u)
    (D : MvPolynomial Slot k →ₗ[k] k) (hd : AtPoint (aeval (pack q p)) D)
    (hD : ∀ i, D (tenEquations k i) = 0) : ∀ i, D (X i) = 0 := by
  let e : MvPolynomial Slot k →ₐ[k] k := aeval (pack q p)
  let Y (i : Label) : MvPolynomial Slot k := X (.inl i)
  let b (i : Fin 3) : MvPolynomial Slot k := X (.inr i)
  have hy : e ∘ Y = q := funext fun i => aeval_X _ _
  have hb (j) : e (b j) = p j := aeval_X _ _
  have hn' (i) : e (Y i) ≠ 0 := (congrFun hy i).trans_ne (hn i)
  have hp : D (∏ i, Y i) = 0 := by
    simpa [tenEquations,systemValues,pack,Y] using hD (.inl 0)
  have hs (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) : D (∑ i, Y i ^ j) = 0 := by
    have hu := hD (.inr ⟨j-1,by omega⟩)
    change D (∑ i, Y i ^ (j-1+1)) = 0 at hu
    rwa [Nat.sub_add_cancel hj] at hu
  have hv (l : Label) : D (expression b (Y l) - expression b (Y 0)) = 0 := by
    by_cases hz : l = 0
    · rw [hz,sub_self,map_zero]
    simpa [tenEquations,systemValues,pack,hz,Y,b] using hD (.inl l)
  have he' : quartic (e (b 0)) (e (b 1)) (e (b 2)) = factor (e ∘ Y) - Polynomial.C u := by
    rw [hb,hb,hb,hy,he]
  obtain ⟨hx,hp'⟩ := hd.tangent_zero hn' hp hs (by rw [hy];exact hc) he' hv
  rintro (i|i)
  · exact hx i
  exact hp' i

theorem ten_jacobian (hn : ∀ i, q i ≠ 0) (hc : (univ.image q).card = 4)
    (he : quartic (p 0) (p 1) (p 2) = factor q - Polynomial.C u) :
    IsUnit (jacobianAt (tenEquations k) (pack q p)) :=
  jacobian_unit (ten_tangent hn hc he)

end Septic.QuarticMotion
