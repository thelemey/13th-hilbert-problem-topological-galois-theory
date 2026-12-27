import Septic.PowersSpan
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! Записка 44, §9. Для трансцендентного g разность g ⊗ 1 − 1 ⊗ g
не является делителем нуля даже без предположения о целостности
всего тензорного произведения. -/
namespace Septic
open Module
open scoped TensorProduct
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem tensor_difference {g : L} (hg : Transcendental F g) :
    (g ⊗ₜ[F] (1 : L)) - ((1 : L) ⊗ₜ[F] g) ∈ nonZeroDivisors (L ⊗[F] L) := by
  classical
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  rw [mul_sub,sub_eq_zero] at hz
  have he (n : ℕ) : z * ((g^n) ⊗ₜ[F] (1 : L)) = z * ((1 : L) ⊗ₜ[F] (g^n)) := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ,← one_mul (1 : L),← Algebra.TensorProduct.tmul_mul_tmul,
        ← Algebra.TensorProduct.tmul_mul_tmul,← mul_assoc,ih,mul_right_comm,hz,
        mul_right_comm,mul_assoc]
  by_contra hn
  let b := Free.chooseBasis F L
  let c := TensorProduct.equivFinsuppOfBasisRight (M := L) b
  obtain ⟨i,hi⟩ := tensor_nonzero_coefficient b hn
  have hl (a : L) (u : L ⊗[F] L) :
      c (u * (a ⊗ₜ[F] (1 : L))) i = a * c u i := by
    induction u with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one]
      simp only [c,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,Algebra.smul_def]
      ring
    | add x y hx hy =>
      rw [add_mul,map_add,Finsupp.add_apply,hx,hy,map_add,Finsupp.add_apply,mul_add]
  obtain ⟨U,hU⟩ := TensorProduct.exists_finset z
  let S := Submodule.span F (U.image Prod.fst : Set L)
  letI : Module.Finite F S := Module.Finite.span_of_finite F (U.image Prod.fst).finite_toSet
  apply powers_escape (a := c z i) hg hi S
  intro n
  rw [← hl,he,hU,Finset.sum_mul,map_sum,Finsupp.finset_sum_apply]
  apply S.sum_mem
  intro j hj
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one]
  rw [show c = _ from rfl,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  exact S.smul_mem _ (Submodule.subset_span (Finset.mem_image_of_mem Prod.fst hj))

end Septic
