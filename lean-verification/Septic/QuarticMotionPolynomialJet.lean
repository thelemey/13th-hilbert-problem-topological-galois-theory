import Septic.QuarticMotionJet
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Записка 62. §5. Первое приращение произвольного многочлена как сумма частных производных. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {ι : Type} {X : ι → M} {t : ι → k} {d : ι → Resid V}
open MvPolynomial

noncomputable def differential [Fintype ι] (r : k →+* Resid V) (t : ι → k) (d : ι → Resid V)
    (P : MvPolynomial ι k) : Resid V :=
  ∑ i, d i * r (eval t (pderiv i P))

theorem Jet.polynomial [Fintype ι] (hr : OverBase V r) (h : ∀ i, Jet r c (X i) (t i) (d i))
    (P : MvPolynomial ι k) :
    Jet r c (aeval X P) (eval t P) (differential r t d P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [differential] using Jet.fixed hr c a
  | add P Q hp hq =>
    simpa only [differential,map_add,mul_add,sum_add_distrib] using hp.add hq
  | mul_X P j hp =>
    rw [map_mul,map_mul,aeval_X,eval_X]
    have he : differential r t d (P * MvPolynomial.X j) =
        differential r t d P * r (t j) + r (eval t P) * d j := by
      simp only [differential,Derivation.leibniz,smul_eq_mul,pderiv_X,Pi.single_apply,
        map_add,map_mul,eval_X,apply_ite (eval t),apply_ite r,map_zero,
        mul_ite,mul_one,mul_zero,mul_add,sum_add_distrib,sum_ite_eq,mem_univ,
        if_true,sum_mul]
      rw [add_comm]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      ring
    rw [he]
    exact hp.mul (h j) hr

end Septic.QuarticMotion
