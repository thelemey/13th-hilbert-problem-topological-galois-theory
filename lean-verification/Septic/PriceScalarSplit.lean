import Septic.PriceRegularModel
import Septic.CostTensorField

/-! Записка 58. §4. Алгебраичность и разделение геометрических точек исходной модели. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField
open scoped Classical TensorProduct IntermediateField
namespace Scalar
variable {k M : Type} [Field k] [Field M] [Algebra k M] {F E D : IntermediateField k M}

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 960000

variable {G B R : Type} [Field B] [CommRing R] [Algebra B M]
    [Algebra B R] {s : M ⊗[B] R ≃ₐ[M] (G → M)}

theorem component_value [Module.Finite B R] (s : M ⊗[B] R ≃ₐ[M] (G → M))
    (b : R) (i : G) : IsAlgebraic B (s ((1:M) ⊗ₜ[B] b) i) := by
  let f := (Pi.evalAlgHom M (fun _ : G => M) i).comp s.toAlgHom
  let a := (f.restrictScalars B).comp Algebra.TensorProduct.includeRight
  exact ((Algebra.IsIntegral.isIntegral (R:=B) b).map a).isAlgebraic

theorem split_separates (s : M ⊗[B] R ≃ₐ[M] (G → M)) :
    Distinguishes (fun b => s ((1:M) ⊗ₜ[B] b)) := by
  intro i j hij
  by_contra! h
  have hh (z : M ⊗[B] R) : s z i = s z j := by
    induction z with
    | zero => rw [map_zero];rfl
    | add z w hz hw => rw [map_add,Pi.add_apply,Pi.add_apply,hz,hw]
    | tmul a b =>
      have he : a ⊗ₜ[B] b = a • ((1:M) ⊗ₜ[B] b) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [he,map_smul,Pi.smul_apply,Pi.smul_apply,h b]
  obtain ⟨z,hz⟩ := s.surjective (fun g => if g = i then 1 else 0)
  have he := hh z
  rw [hz] at he
  simp [Ne.symm hij] at he

variable [Group G] {A P : Type} [Field A] [Field P] [Algebra A P] [Algebra A E]
    [Algebra A M] [IsScalarTower A E M] {π : (M ≃ₐ[E] M) → G}
    {f : P →ₐ[A] (G → M)}

theorem tensor_aligned (ha : ∀ a, Aligned π (f a)) (z : E ⊗[A] P) :
    Aligned π (evaluate E f z) := by
  intro σ g
  induction z with
  | zero => rw [map_zero];exact map_zero _
  | add z w hz hw => rw [map_add,Pi.add_apply,Pi.add_apply,map_add,hz,hw]
  | tmul e a => rw [evaluate_tmul,evaluate_tmul,map_mul,σ.commutes,ha a σ g]

end Scalar

end Septic.Price
