import Septic.LogSums
import Septic.HamiltonHessian
import Septic.HamiltonMoments

/-! Записка 44, §2. В любой исходной координате конечный
гамильтонов полюс является общим нулём H и его производной. -/
namespace Septic
open Polynomial Finset
variable {M : Type} [Field M] [CharZero M] {x : Label → M} {z : M}

theorem finite_pole (hn : ∀ i, z-x i ≠ 0) {a b : M} (hb : b ≠ 0)
    (h : Hamilton (fun i => a+b*(z-x i)⁻¹)) :
    eval z (hessian7 (sevenPolynomial x)) = 0 ∧
      eval z (derivative (hessian7 (sevenPolynomial x))) = 0 := by
  let P := sevenPolynomial x
  let u := logSum univ x z 1
  let v := logSum univ x z 2
  let w := logSum univ x z 3
  obtain ⟨h₂,h₃⟩ := affine_moments (fun i => (z-x i)⁻¹) hb h
  have hv : 7*v = u^2 := by simpa [u,v,logSum] using h₂
  have hw : 49*w = u^3 := by simpa [u,w,logSum] using h₃
  obtain ⟨he,hf,hg⟩ := log_derivatives univ x z hn
  change eval z (derivative P) = eval z P*u at he
  change eval z (derivative (derivative P)) = eval z P*(u^2-v) at hf
  change eval z (derivative (derivative (derivative P))) =
    eval z P*(u^3-3*u*v+2*w) at hg
  have hh : derivative (hessian7 P) =
      7*P*derivative (derivative (derivative P)) - 5*derivative P*derivative (derivative P) := by
    rw [hessian7,pow_two]
    simp only [map_sub,derivative_mul,derivative_ofNat]
    ring
  change eval z (hessian7 P) = 0 ∧ eval z (derivative (hessian7 P)) = 0
  rw [hh,hessian7]
  simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,hg,hf,he]
  constructor
  · linear_combination -(eval z P)^2 * hv
  · linear_combination (-16*u*(eval z P)^2/7)*hv + (2*(eval z P)^2/7)*hw

end Septic
