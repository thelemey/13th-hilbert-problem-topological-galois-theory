import Septic.NewtonThree

/-! Записка 44, §2. Первые три производные произведения линейных
множителей в точке вне конфигурации, включая случай кратных точек. -/
namespace Septic
open Polynomial Finset
variable {ι M : Type} [Field M]

noncomputable def logSum (s : Finset ι) (x : ι → M) (z : M) (n : ℕ) :=
  ∑ i ∈ s, ((z-x i)⁻¹)^n

theorem log_derivatives (s : Finset ι) (x : ι → M) (z : M) (hn : ∀ i, z-x i ≠ 0) :
    let P := pointsPolynomial s x
    let u := logSum s x z 1
    let v := logSum s x z 2
    let w := logSum s x z 3
    eval z (derivative P) = eval z P*u ∧
    eval z (derivative (derivative P)) = eval z P*(u^2-v) ∧
    eval z (derivative (derivative (derivative P))) = eval z P*(u^3-3*u*v+2*w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pointsPolynomial,logSum]
  | @insert i s hi ih =>
    let P := pointsPolynomial s x
    have he : pointsPolynomial (insert i s) x = (X-C (x i))*P := prod_insert hi
    have hs (n : ℕ) : logSum (insert i s) x z n =
        ((z-x i)⁻¹)^n + logSum s x z n := sum_insert hi
    obtain ⟨h₁,h₂,h₃⟩ := ih
    dsimp only
    rw [he,hs,hs,hs]
    simp only [derivative_mul,map_sub,map_add,derivative_X,derivative_C,sub_zero,
      one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,pow_one]
    dsimp only [P]
    rw [h₁,h₂,h₃]
    have h := hn i
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end Septic
