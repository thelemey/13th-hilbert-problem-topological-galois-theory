import Septic.HasseCurveScale
import Septic.HasseChangeBasis

/-! Записка 55. §6. Два рациональных аргумента, обращающихся в нуль на остаточной кривой. Условие (7) с очищенными знаменателями. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {k M : Type} [Field k] [Field M] [Algebra k M]

structure Ratio3 (R : Type) [CommRing R] where
  num : Tri R
  den : Tri R

namespace Ratio3

noncomputable def value (U : Ratio3 R) (f : R →+* M) (a b c : M) : M :=
  atThree f a b c U.num / atThree f a b c U.den

def Vanishes (U : Ratio3 R) (g : R →+* k) : Prop :=
  onCurve g U.num = 0 ∧ onCurve g U.den ≠ 0

def Transverse (U V : Ratio3 R) (g : R →+* k) : Prop :=
  onCurve g (pderiv 1 U.num) * onCurve g (pderiv 2 V.num) -
  onCurve g (pderiv 2 U.num) * onCurve g (pderiv 1 V.num) ≠ 0

noncomputable def along (g : R →+* M) (t : M) : Tri R →+* M :=
  atThree g t t (t^6)

noncomputable def entry (U : Ratio3 R) (g : R →+* M) (t : M) (i : Fin 3) : M :=
  along g t (pderiv i U.num)

variable {U V : Ratio3 R} {g : R →+* k} {t : M}

theorem Vanishes.at_parameter (h : U.Vanishes g) (ht : Transcendental k t) :
    along ((algebraMap k M).comp g) t U.num = 0 ∧
    along ((algebraMap k M).comp g) t U.den ≠ 0 := by
  unfold along
  rw [← eval_curve,← eval_curve,h.1,map_zero]
  exact ⟨rfl,(map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr h.2⟩

theorem Transverse.at_parameter (h : U.Transverse V g) (ht : Transcendental k t) :
    let j := (algebraMap k M).comp g
    U.entry j t 1 * V.entry j t 2 - U.entry j t 2 * V.entry j t 1 ≠ 0 := by
  have he := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr h
  rw [map_sub,map_mul,map_mul,eval_curve,eval_curve,eval_curve,eval_curve] at he
  exact he

theorem along_mem (g : R →+* k) (t : M) (P : Tri R) :
    along ((algebraMap k M).comp g) t P ∈ k⟮t⟯ := by
  rw [along,← eval_curve]
  exact algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton _ _)

end Ratio3

end Septic.HasseWitt
