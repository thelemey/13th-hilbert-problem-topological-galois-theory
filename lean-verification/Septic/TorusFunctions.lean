import Septic.TorusProducts
import Septic.TorusSameRange
import Septic.SplitTensor

/-! Записка 57. §3. Явная модель алгебры над меньшим полем из нормированных квадратных корней. -/
namespace Septic.Torus
open Finset Module
open scoped Classical TensorProduct
variable {B C Ω : Type} [Field B] [Field C] [Field Ω] [Algebra B C] [Algebra B Ω]
    [Algebra C Ω] [IsScalarTower B C Ω] {ι : Type} [Fintype ι] {n : ℕ}
variable {y w : Fin n → Ω}

def coordinate (w : Fin n → Ω) (i : Fin n) (b : Bits n) : Ω := signed (b i) (w i)

noncomputable def model (B : Type) [Field B] [Algebra B Ω] (w : Fin n → Ω) :
    Subalgebra B (Bits n → Ω) :=
  Algebra.adjoin B (Set.range (coordinate w))

theorem coordinate_mem (B : Type) [Field B] [Algebra B Ω] (w : Fin n → Ω) (i : Fin n) :
    coordinate w i ∈ model B w :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem model_size (h : ∀ i, ∃ a : B, w i ^ 2 = algebraMap B Ω a) :
    FiniteDimensional B (model B w) ∧ finrank B (model B w) ≤ 2 ^ n := by
  apply square_size
  intro i
  obtain ⟨a,ha⟩ := h i
  refine ⟨a,funext fun b => ?_⟩
  exact (twist_sq b w i).trans ha

noncomputable def combine (C : Type) [Field C] [Algebra B C] [Algebra C Ω]
    [IsScalarTower B C Ω] (R : Subalgebra B (Bits n → Ω)) :
    C ⊗[B] R →ₐ[C] (Bits n → Ω) :=
  Algebra.TensorProduct.lift (Algebra.ofId C _) R.val (fun _ _ => Commute.all _ _)

theorem combine_tmul (R : Subalgebra B (Bits n → Ω)) (c : C) (a : R) (i : Bits n) :
    combine C R (c ⊗ₜ[B] a) i = algebraMap C Ω c * a.val i := rfl

theorem combine_coord (C : Type) [Field C] [Algebra B C] [Algebra C Ω]
    [IsScalarTower B C Ω] (R : Subalgebra B (Bits n → Ω)) (a : R) :
    a.val ∈ (combine C R).range := by
  refine ⟨(1:C) ⊗ₜ[B] a,?_⟩
  funext i
  change combine C R ((1:C) ⊗ₜ[B] a) i = _
  rw [combine_tmul,map_one,one_mul]

theorem combine_wave (c : Fin n → C) (hc : ∀ i, algebraMap C Ω (c i) * w i = y i) :
    wave y ∈ (combine C (model B w)).range := by
  let R := model B w
  have he : wave y = ∑ i, algebraMap C (Bits n → Ω) (c i) * coordinate w i := by
    funext b
    rw [wave,sum_apply]
    apply sum_congr rfl
    intro i _
    change signed (b i) (y i) = algebraMap C Ω (c i) * signed (b i) (w i)
    rw [← hc]
    unfold signed
    split <;> simp
  rw [he]
  refine (combine C R).range.sum_mem fun i _ =>
    mul_mem ((combine C R).range.algebraMap_mem _) ?_
  exact combine_coord C R ⟨_,coordinate_mem B w i⟩

end Septic.Torus
