import Septic.HasseRatioCurve
import Septic.HasseJacobianEquation

/-! Записка 55. §6. Вычитание подъёмов констант. Ненулевой знаменатель в вычетах на кривой не обращается в нуль в общей точке. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W : ValuationSubring K} {f : R →+* K} {g : R →+* Resid W}
    {a b c : Ω} {U Z : Ratio3 R} {r s : R}

theorem generic_nonzero (hf : ∀ i, Reduces W (f i) (g i))
    (hi : AlgebraicIndependent K ![a,b,c]) {P : Tri R} (h : onCurve g P ≠ 0) :
    atThree ((algebraMap K Ω).comp f) a b c P ≠ 0 := by
  intro hz
  have he : aeval ![a,b,c] (MvPolynomial.map f P) = (0:Ω) :=
    (eval₂Hom_map_hom f ![a,b,c] (algebraMap K Ω) P).trans hz
  have hp : MvPolynomial.map f P = 0 := hi (he.trans (map_zero _).symm)
  have hc : onCurve f P = 0 := by
    unfold onCurve atThree
    rw [← eval₂Hom_map_hom,hp,map_zero]
  apply h
  ext i
  have hr := hf ((onCurve (RingHom.id R) P).coeff i)
  rw [← Polynomial.coeff_map,← Polynomial.coeff_map,map_curve,map_curve,hc,
    Polynomial.coeff_zero] at hr
  rw [Polynomial.coeff_zero]
  exact hr.unique (Reduces.zero W)

namespace Ratio3

noncomputable def center (U : Ratio3 R) (r : R) : Ratio3 R :=
  ⟨U.num - C r * U.den,U.den⟩

theorem center_value {e : R →+* Ω} (h : atThree e a b c U.den ≠ 0) (r : R) :
    (U.center r).value e a b c = U.value e a b c - e r := by
  simp only [center,value,map_sub,map_mul,atThree_C,sub_div,mul_div_cancel_right₀ _ h]

theorem center_vanishes (h : onCurve g U.num = Polynomial.C (g r) * onCurve g U.den)
    (hn : onCurve g U.den ≠ 0) : (U.center r).Vanishes g := by
  refine ⟨?_,hn⟩
  change onCurve g (U.num - C r * U.den) = 0
  rw [map_sub,map_mul,h,sub_eq_zero]
  rw [onCurve,atThree_C,RingHom.comp_apply]

theorem center_entry (g : R →+* K) (U : Ratio3 R) (r : R) (i : Fin 3) :
    onCurve g (pderiv i (U.center r).num) =
    rowEntry (Polynomial.C.comp g) Polynomial.X Polynomial.X (Polynomial.X^6)
      (Polynomial.C (g r)) U.num U.den i := by
  simp only [center,map_sub,pderiv_mul,pderiv_C,zero_mul,zero_add,onCurve,map_mul,
    atThree_C,RingHom.comp_apply,rowEntry]

end Ratio3

end Septic.HasseWitt
