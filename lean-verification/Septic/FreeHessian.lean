import Septic.HessianDirection
import Septic.HessianInfinity

/-! Записки 47 и 49. Открытое условие берём немного сильнее.
Исключаем всякий корень гессиана на бесконечности и все кратные
конечные корни, включая совпадения с метками. -/
namespace Septic
open Polynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M}

def SimpleHessian (x : Label → M) : Prop :=
  let H := hessian7 (sevenPolynomial x)
  H.coeff 10 ≠ 0 ∧ ∀ z, H.eval z = 0 → (derivative H).eval z ≠ 0

theorem SimpleHessian.no_double (h : SimpleHessian x) (p : Option M) :
    ¬ HessianDouble (sevenPolynomial x) p := by
  intro hp
  cases p with
  | none => exact h.1 (coeff_eq_zero_of_natDegree_lt
      ((show (hessian7 (sevenPolynomial x)).natDegree ≤ 8 from hp).trans_lt (by decide)))
  | some z => exact h.2 z hp.2.1 hp.2.2

theorem SimpleHessian.no_hamilton [CharZero M] (h : SimpleHessian x) : ¬ Hamiltonian x := by
  rintro ⟨p,hp⟩
  exact h.no_double p (hamilton_pole_double hp)

theorem hessian_at_label [CharZero M] (hi : Function.Injective x) (i : Label) :
    eval (x i) (hessian7 (sevenPolynomial x)) ≠ 0 := by
  let Q := ∏ j ∈ univ.erase i, (X-C (x j))
  have he : sevenPolynomial x = (X-C (x i))*Q :=
    (mul_prod_erase univ (fun j => X-C (x j)) (mem_univ i)).symm
  have hn : eval (x i) Q ≠ 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun j h => sub_ne_zero.mpr (hi.ne (mem_erase.mp h).1.symm)
  exact hessian_at_simple (by simp [he]) (by simpa [he,derivative_mul] using hn)

theorem independent_hessian [CharZero M] (hi : AlgebraicIndependent k x) : SimpleHessian x := by
  refine ⟨independent_leading hi,fun z he hd => independent_no_finite_double hi z ⟨?_,he,hd⟩⟩
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C]
  apply prod_ne_zero_iff.mpr
  intro i _
  exact sub_ne_zero.mpr fun hh => hessian_at_label hi.injective i (hh ▸ he)

namespace HessianFamily
variable {R : Type} [CommRing R]

noncomputable def poly (w : Label → R) : R[X] :=
  let P := ∏ i, (X-C (w i))
  7*P*derivative (derivative P) - 6*(derivative P)^2

theorem mapped (φ : R →+* M) (w : Label → R) :
    (poly w).map φ = hessian7 (sevenPolynomial (φ ∘ w)) := by
  simp only [poly,hessian7,sevenPolynomial,pointsPolynomial,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,← derivative_map,
    Polynomial.map_prod,Polynomial.map_X,Polynomial.map_C,Function.comp_apply]

end HessianFamily
end Septic
