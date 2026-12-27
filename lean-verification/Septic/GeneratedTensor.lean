import Septic.GeneratedStep
import Septic.TensorAction

/-! Поле, порождённое на этапе E алгебраическими над B
элементами, сохраняет это свойство после присоединения алгебраических
элементов над подполем C ⊆ B. -/
namespace Septic
open IntermediateField
open scoped TensorProduct

variable {B C E M T D : Type} [Field B] [Field C] [Field E] [Field M] [Field T] [Field D]
    [Algebra B M] [Algebra E M]
    [Algebra B T] [Algebra E T] [Algebra M T]
    [IsScalarTower B M T] [IsScalarTower E M T]

theorem GeneratedOver.map_mem (h : GeneratedOver B E M) (x : M) :
    algebraMap M T x ∈ adjoin E (algebraicClosure B T : Set T) := by
  let S := adjoin E (algebraicClosure B T : Set T)
  let f := IsScalarTower.toAlgHom E M T
  have hh : adjoin E (algebraicClosure B M : Set M) ≤ S.comap f := by
    apply adjoin_le_iff.mpr
    intro z hz
    exact subset_adjoin E (algebraicClosure B T : Set T)
      ((map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom B M T)).mpr hz)
  rw [show adjoin E (algebraicClosure B M : Set M) = ⊤ from h] at hh
  exact hh (show x ∈ (⊤ : IntermediateField E M) from trivial)

variable [Algebra C B] [Algebra C M] [Algebra C T] [Algebra C D]
    [IsScalarTower C M T] [IsScalarTower C B T] [Algebra.IsAlgebraic C D]

theorem GeneratedOver.tensor (h : GeneratedOver B E M) (e : M ⊗[C] D ≃ₐ[M] T) :
    GeneratedOver B E T := by
  let S := adjoin E (algebraicClosure B T : Set T)
  let j := (e.restrictScalars C).toAlgHom.comp
    (Algebra.TensorProduct.includeRight : D →ₐ[C] M ⊗[C] D)
  have hj (d : D) : j d ∈ S := by
    have ha := (Algebra.IsAlgebraic.isAlgebraic (R := C) d).algHom j
    exact subset_adjoin E (algebraicClosure B T : Set T)
      (mem_algebraicClosure_iff.mpr (ha.tower_top B))
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  obtain ⟨v,rfl⟩ := e.surjective z
  change e v ∈ S
  induction v with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul a d =>
    have he : e (a ⊗ₜ[C] d) = algebraMap M T a * j d := by
      rw [← e.commutes]
      change _ = e (a ⊗ₜ[C] (1 : D)) * e ((1 : M) ⊗ₜ[C] d)
      rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he]
    exact S.mul_mem (h.map_mem a) (hj d)
  | add v w hv hw => rw [map_add]; exact S.add_mem hv hw

end Septic
