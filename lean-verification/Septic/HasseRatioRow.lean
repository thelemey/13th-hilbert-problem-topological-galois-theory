import Septic.HasseJacobianEquation
import Septic.HasseRatioCurve

/-! Записка 55. §6. Связи для дроби, значение которой принадлежит базе. Ненулевой знаменатель даёт исходное уравнение и нулевой вычет значения. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R A Ω : Type} [CommRing R] [Field A] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} {g : R →+* Resid V} {t : Resid V}
    {U : Ratio3 R} {b c : Ω} (hb : Reduces V b t) (hc : Reduces V c (t^6))

namespace Ratio3

include hb hc

theorem row {f : R →+* A} {a l : A}
    (hf : ∀ i, Reduces V (algebraMap A Ω (f i)) (g i))
    (ha : Reduces V (algebraMap A Ω a) t)
    (hu : along g t U.num = 0 ∧ along g t U.den ≠ 0)
    (hl : U.value ((algebraMap A Ω).comp f) (algebraMap A Ω a) b c = algebraMap A Ω l) :
    JacobianRow A V b c t (t^6) (U.entry g t 1) (U.entry g t 2) := by
  let e := (algebraMap A Ω).comp f
  have he (r) : Reduces V (e r) (g r) := hf r
  have hp := reduce_three he ha hb hc U.num
  have hq := reduce_three he ha hb hc U.den
  have hd := hq.ne_zero hu.2
  have h : Equation f a l b c U.num U.den := (div_eq_iff hd).mp hl
  have hz : Reduces V (algebraMap A Ω l) 0 := by
    rw [← hl]
    have hr := hp.div hq hu.2
    rw [show atThree g t t (t^6) U.num = 0 from hu.1,zero_div] at hr
    exact hr
  have hr := Equation.row hf ha hb hc hz h
  simp only [rowEntry,zero_mul,sub_zero] at hr
  exact hr

theorem row_of_mem {K : Type} [Field K] [Algebra K Ω] {F : IntermediateField K Ω}
    {a : Ω} {f : R →+* K} (hf : ∀ i, Reduces V (algebraMap K Ω (f i)) (g i))
    (ha : Reduces V a t) (hu : along g t U.num = 0 ∧ along g t U.den ≠ 0)
    (hm : U.value ((algebraMap K Ω).comp f) a b c ∈ F) :
    JacobianRow F⟮a⟯ V b c t (t^6) (U.entry g t 1) (U.entry g t 2) := by
  let x : F⟮a⟯ := ⟨a,mem_adjoin_simple_self F a⟩
  let l := algebraMap F F⟮a⟯ (⟨_,hm⟩ : F)
  let e := (algebraMap F F⟮a⟯).comp ((algebraMap K F).comp f)
  exact U.row hb hc (f:=e) (a:=x) (l:=l) hf ha hu rfl

end Ratio3

end Septic.HasseWitt
