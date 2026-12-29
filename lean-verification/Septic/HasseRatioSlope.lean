import Septic.HasseRatioCurve
import Septic.HasseDividedDifference

/-! Записка 55. §6. Вычет нормированной рациональной функции равен линейной форме, заданной строкой Якоби. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W : ValuationSubring K} {V : ValuationSubring Ω} {j : Resid W →+* Resid V}
    {f : R →+* K} {g : R →+* Resid W} {a b c : Ω} {d : K} {t p q : Resid V}
    (hf : ∀ i, Reduces W (f i) (g i)) (hj : ExtendsPlace W V j)
    (ha : Reduces V a t) (hb : Reduces V b t) (hc : Reduces V c (t^6))
    (hp : Reduces V ((b-a)/algebraMap K Ω d) p)
    (hq : Reduces V ((c-a^6)/algebraMap K Ω d) q)

namespace Ratio3

include hf hj ha hb hc hp hq

theorem normalized_num {P : Tri R} (h : ScaledCoeffs W d (onCurve f P)) :
    let F := (algebraMap K Ω).comp f
    let G := j.comp g
    Reduces V (atThree F a b c P / algebraMap K Ω d)
      (along G t (pderiv 1 P)*p + along G t (pderiv 2 P)*q) := by
  let F := (algebraMap K Ω).comp f
  let G := j.comp g
  have he (r : R) : Reduces V (F r) (G r) := hj.map (hf r)
  obtain ⟨x,y,hx,hy,hs⟩ := divided he ha ha (ha.pow 6) hb hc P
  have hr := h.specialize hj ha
  rw [eval_curve] at hr
  have hu := ((hx.mul hp).add (hy.mul hq)).add hr
  rw [add_zero,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,← hs,
    sub_add_cancel] at hu
  exact hu

theorem normalized_value {U : Ratio3 R} (h : ScaledCoeffs W d (onCurve f U.num))
    (hn : along (j.comp g) t U.den ≠ 0) :
    let F := (algebraMap K Ω).comp f
    let G := j.comp g
    ∃ z, Reduces V (U.value F a b c / algebraMap K Ω d) z ∧
      z * along G t U.den = U.entry G t 1*p + U.entry G t 2*q := by
  let F := (algebraMap K Ω).comp f
  let G := j.comp g
  have he (r : R) : Reduces V (F r) (G r) := hj.map (hf r)
  have hu := normalized_num hf hj ha hb hc hp hq h
  have hv := reduce_three he ha hb hc U.den
  have hz := hu.div hv hn
  rw [div_right_comm] at hz
  exact ⟨_,hz,div_mul_cancel₀ _ hn⟩

end Ratio3

end Septic.HasseWitt
