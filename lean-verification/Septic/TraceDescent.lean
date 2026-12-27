import Septic.RegularTensor
import Mathlib.RingTheory.Trace.Basic

/-! Записка 39, §3. Спуск следа и формула координат относительно
базиса констант. Они нужны для перехода от полей к нормальным моделям. -/
namespace Septic
open Module
open scoped TensorProduct

variable {C E B A : Type} [Field C] [Field E] [Field B] [Field A]
    [Algebra C E] [Algebra C B] [Algebra C A] [Algebra E A] [IsScalarTower C E A]
    (t : E ⊗[C] B ≃ₐ[E] A)

noncomputable def constantMap : B →ₐ[C] A :=
  (t.restrictScalars C).toAlgHom.comp Algebra.TensorProduct.includeRight

theorem scalar_constant (a : E) (x : B) : t (a ⊗ₜ[C] x) = a • constantMap t x := by
  change _ = a • t (1 ⊗ₜ[C] x)
  rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

variable [FiniteDimensional C B]

theorem trace_constantMap (x : B) :
    Algebra.trace E A (constantMap t x) = algebraMap C E (Algebra.trace C B x) := by
  change Algebra.trace E A (t (1 ⊗ₜ[C] x)) = _
  rw [Algebra.trace_eq_of_algEquiv,Algebra.trace_apply,Algebra.trace_apply,
    ← LinearMap.trace_baseChange]
  congr 1
  apply LinearMap.ext
  intro z
  induction z with
  | zero => rw [map_zero,map_zero]
  | tmul a b =>
    change (1 ⊗ₜ[C] x) * (a ⊗ₜ[C] b) = a ⊗ₜ[C] (x*b)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  | add z w hz hw => rw [map_add,map_add,hz,hw]

variable [Algebra.IsSeparable C B]

theorem trace_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι C B) (y : A) :
    let b' := (Algebra.traceForm C B).dualBasis (traceForm_nondegenerate C B) b
    ∑ i, Algebra.trace E A (y * constantMap t (b i)) • constantMap t (b' i) = y := by
  let b' := (Algebra.traceForm C B).dualBasis (traceForm_nondegenerate C B) b
  obtain ⟨z,rfl⟩ := t.surjective y
  induction z with
  | zero => simp
  | add z w hz hw =>
    simp only [map_add,add_mul,add_smul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hz hw
  | tmul a x =>
    have he := congrArg (constantMap t) (b'.sum_repr x)
    simp only [b',LinearMap.BilinForm.dualBasis_repr_apply,Algebra.traceForm_apply,
      map_sum,map_smul] at he
    rw [scalar_constant]
    refine Eq.trans ?_ (congrArg (fun z : A => a • z) he)
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,← map_mul,map_smul,trace_constantMap,smul_eq_mul,mul_smul,
      IsScalarTower.algebraMap_smul]

end Septic
