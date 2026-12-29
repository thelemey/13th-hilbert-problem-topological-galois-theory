import Septic.HamiltonPole

/-! Записки 47 и 49. При кратном конечном корне гессиана
логарифмические суммы удовлетворяют двум уравнениям. -/
namespace Septic
open Finset Polynomial
variable {M : Type} [Field M] [CharZero M] {x : Label → M} {z : M}

def Balanced (w : Label → M) : Prop :=
  7*(∑ i, w i^2) = (∑ i, w i)^2 ∧ 49*(∑ i, w i^3) = (∑ i, w i)^3

theorem finite_balanced (h : HessianDouble (sevenPolynomial x) (some z)) :
    (∀ i, z-x i ≠ 0) ∧ Balanced (fun i => (z-x i)⁻¹) := by
  let P := sevenPolynomial x
  let u := logSum univ x z 1
  let v := logSum univ x z 2
  let w := logSum univ x z 3
  obtain ⟨hn,ha,hb⟩ := h
  have hh : ∀ i, z-x i ≠ 0 := by
    intro i he
    apply hn
    simp only [sevenPolynomial,pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ i) (by rwa [eval_sub,eval_X,eval_C])
  obtain ⟨he,hf,hg⟩ := log_derivatives univ x z hh
  change eval z (derivative P) = eval z P*u at he
  change eval z (derivative (derivative P)) = eval z P*(u^2-v) at hf
  change eval z (derivative (derivative (derivative P))) =
    eval z P*(u^3-3*u*v+2*w) at hg
  have hd : derivative (hessian7 P) =
      7*P*derivative (derivative (derivative P))-5*derivative P*derivative (derivative P) := by
    rw [hessian7,pow_two]
    simp only [map_sub,derivative_mul,derivative_ofNat]
    ring
  change eval z (hessian7 P) = 0 at ha
  change eval z (derivative (hessian7 P)) = 0 at hb
  rw [hd] at hb
  rw [hessian7] at ha
  simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,hg,hf,he] at ha hb
  have hv : 7*v = u^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    change (eval z P)^2*(7*v) = (eval z P)^2*u^2
    linear_combination -ha
  have hw : 49*w = u^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    change (eval z P)^2*(49*w) = (eval z P)^2*u^3
    linear_combination 7*hb/2 - 8*u*ha
  exact ⟨hh,by simpa [Balanced,u,v,w,logSum] using And.intro hv hw⟩

end Septic
