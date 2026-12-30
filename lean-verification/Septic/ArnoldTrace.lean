import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.Trace.Basic

/-! Записка 01, §5. Ортогональный базис формы следа и репер
после скалярного расширения, содержащего корни из диагональных элементов. -/
namespace Septic.Arnold
open Module LinearMap Algebra
open scoped TensorProduct
variable {K V E : Type} [Field K] [Field V] [Algebra K V] [Field E] [Algebra K E]
    {ι : Type} [DecidableEq ι]

theorem diagonal_trace (K V : Type) [Field K] [CharZero K] [Field V]
    [Algebra K V] [FiniteDimensional K V] :
    ∃ b : Basis (Fin (finrank K V)) K V, ∃ a : Fin (finrank K V) → K,
      (∀ i, a i ≠ 0) ∧ ∀ i j, traceForm K V (b i) (b j) = if i = j then a i else 0 := by
  letI : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have hs : LinearMap.IsSymm (traceForm K V) := by
    rw [← BilinForm.isSymm_iff]
    exact traceForm_isSymm K
  obtain ⟨b,hb⟩ := BilinForm.exists_orthogonal_basis hs
  refine ⟨b,fun i => traceForm K V (b i) (b i),?_,?_⟩
  · exact hb.not_isOrtho_basis_self_of_separatingLeft
      (traceForm_nondegenerate K V)
  intro i j
  split
  · subst j; rfl
  · exact hb (by assumption : i ≠ j)

theorem frame (b : Basis ι K V) (a : ι → K) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i j, traceForm K V (b i) (b j) = if i = j then a i else 0)
    (u : ι → E) (hu : ∀ i, (u i)^2 = algebraMap K E (a i)) :
    ∃ c : Basis ι E (E ⊗[K] V), ∀ i j,
      (traceForm K V).baseChange E (c i) (c j) = if i = j then 1 else 0 := by
  have hn (i) : u i ≠ 0 := fun hz => ((map_ne_zero (algebraMap K E)).mpr (ha i))
    (by rw [← hu,hz];simp)
  let w : ι → Eˣ := fun i => (Units.mk0 (u i) (hn i))⁻¹
  let c := (b.baseChange E).unitsSMul w
  have hc (i) : c i = (u i)⁻¹ ⊗ₜ[K] b i := by
    unfold c
    rw [Basis.unitsSMul_apply,Basis.baseChange_apply]
    change (u i)⁻¹ • ((1 : E) ⊗ₜ[K] b i) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  refine ⟨c,fun i j => ?_⟩
  rw [hc,hc,BilinForm.baseChange_tmul,hb,Algebra.smul_def]
  split
  · subst j
    rw [← hu,← sq,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (hn _))]
  · rw [map_zero,zero_mul]

end Septic.Arnold
