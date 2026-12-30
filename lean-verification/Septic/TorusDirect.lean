import Septic.TorusRoute
import Mathlib.RingTheory.AdjoinRoot

/-! Записка 57. §1. Спуск алгебры уравнения по изоморфизму после расширения скаляров. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
open scoped TensorProduct
variable {D : IntermediateField k E} {d : ℕ}

open Polynomial

/-- Спуск самого факторкольца E[T]/(p). Не требуется, чтобы генератор T
спускался. В нижних оценках достаточно конечности алгебры-модели. -/
def Direct (E : IntermediateField k Ω) (p : Polynomial E) (d : ℕ) : Prop :=
  ∃ D : IntermediateField k E, Algebra.trdeg k D ≤ d ∧
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra D R) (_ : Module.Finite D R),
      Nonempty (E ⊗[D] R ≃ₐ[E] AdjoinRoot p)

section
variable {B C : Type} [Field B] [Field C] [Algebra B C] [Algebra B Ω] [Algebra C Ω]
    [IsScalarTower B C Ω]

theorem tensor_values {R : Type} [CommRing R] [Algebra B R] [Module.Finite B R]
    {ι : Type} [Finite ι] (f : ι → (C ⊗[B] R →ₐ[C] Ω)) (z : C ⊗[B] R) :
    ∃ S : Set Ω, S.Finite ∧ (∀ b ∈ S, IsAlgebraic B b) ∧
      ∀ i, f i z ∈ adjoin C S := by
  induction z with
  | zero => exact ⟨∅,Set.finite_empty,by simp,by simp⟩
  | tmul a b =>
    let g (i) : R →ₐ[B] Ω :=
      ((f i).restrictScalars B).comp Algebra.TensorProduct.includeRight
    refine ⟨Set.range (fun i => g i b),Set.finite_range _,?_,fun i => ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R:=B) b).map (g i)).isAlgebraic
    have he : f i (a ⊗ₜ[B] b) = algebraMap C Ω a * g i b := by
      change _ = algebraMap C Ω a * f i ((1:C) ⊗ₜ[B] b)
      rw [← (f i).commutes,← map_mul]
      change _ = f i ((a ⊗ₜ[B] (1:R)) * ((1:C) ⊗ₜ[B] b))
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he]
    exact mul_mem ((adjoin C _).algebraMap_mem _) (subset_adjoin C _ (Set.mem_range_self i))
  | add z w hz hw =>
    obtain ⟨S,hs,ha,h₁⟩ := hz
    obtain ⟨T,ht,hb,h₂⟩ := hw
    refine ⟨S ∪ T,hs.union ht,fun a h => h.elim (ha a) (hb a),fun i => ?_⟩
    rw [map_add,adjoin_union]
    exact add_mem ((show adjoin C S ≤ _ from le_sup_left) (h₁ i))
      ((show adjoin C T ≤ _ from le_sup_right) (h₂ i))

end

end Septic.Torus
