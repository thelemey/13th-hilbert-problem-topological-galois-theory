import Septic.QuarticMotionInputCoefficients
import Septic.QuarticMotionPrimitive

/-! Записка 62. §4. Значения первообразной на специализации семёрки. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}

noncomputable def jPoint (x : Label → M) : Label → M :=
  values x (J ((sevenPolynomial x).coeff 3) ((sevenPolynomial x).coeff 2)
    ((sevenPolynomial x).coeff 1))

theorem jPoint_eq (hf : sevenPolynomial x = septic a b z) :
    jPoint x = values x (J a b z) := by
  unfold jPoint
  rw [hf]
  norm_num [septic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]

omit [Algebra k M] in
theorem jPoint_map (r : k →+* M) (t : Label → k) (l : Label) :
    r (jPoint t l) = jPoint (r ∘ t) l := by
  have he : sevenPolynomial (r ∘ t) = (sevenPolynomial t).map r := by
    simp [sevenPolynomial,pointsPolynomial,Polynomial.map_prod,Polynomial.map_sub]
  simp [jPoint,he,coeff_map,values,J,map_div₀,map_ofNat]

theorem J_red [CharZero (Resid V)] (h : ∀ l, Reduces V (x l) (q l)) (l : Label) :
    Reduces V (jPoint x l) (jPoint q l) := by
  have h₃ := coefficients_reduce h 3
  have h₂ := coefficients_reduce h 2
  have h₁ := coefficients_reduce h 1
  have hn := (Reduces.zero V).sub h₃
  rw [zero_sub,zero_sub] at hn
  have ht := (Reduces.ofNat V 5).div (Reduces.ofNat V 3) (by norm_num)
  simp only [jPoint,values,J,eval_sub,eval_neg,eval_mul,eval_C,eval_pow,eval_ofNat,eval_X]
  exact (((hn.mul ((h l).pow 4)).sub ((ht.mul h₂).mul ((h l).pow 3))).sub
    (((Reduces.ofNat V 3).mul h₁).mul ((h l).pow 2))).sub ((Reduces.ofNat V 7).mul (h l))

end Septic.QuarticMotion
