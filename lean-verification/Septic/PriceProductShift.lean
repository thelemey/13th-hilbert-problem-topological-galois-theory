import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Записка 58. §8. Преобразование двух подпространств поля с сохранением суммы размерностей. -/
namespace Septic.Price
open Module Submodule
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {A B : Submodule K L}

theorem product_shift (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    {x y : L} (hx : x ∈ A) (hy : y ∈ B) (hn : x*y ∉ A) :
    ∃ C D : Submodule K L, (1:L) ∈ C ∧ (1:L) ∈ D ∧ C * D ≤ A * B ∧
      finrank K C + finrank K D = finrank K A + finrank K B ∧ finrank K D < finrank K B := by
  have hn' : x ≠ 0 := fun hh => hn (by rw [hh,zero_mul];exact A.zero_mem)
  let e : L ≃ₗ[K] L := LinearEquiv.ofBijective (LinearMap.mulLeft K x)
    ⟨fun _ _ h => mul_left_cancel₀ hn' h,fun z => ⟨x⁻¹*z,mul_inv_cancel_left₀ hn' z⟩⟩
  let T := e.toLinearMap
  let C := A ⊔ B.map T
  let D := B ⊓ A.comap T
  have hd : (1:L) ∈ D := ⟨hb,show x * 1 ∈ A by rwa [mul_one]⟩
  refine ⟨C,D,(show A ≤ C from le_sup_left) ha,hd,?_,?_,?_⟩
  · rw [show C = A ⊔ B.map T from rfl,Submodule.sup_mul]
    refine sup_le (Submodule.mul_le.mpr (fun _ ha _ hb => mul_mem_mul ha hb.1))
      (Submodule.mul_le.mpr ?_)
    rintro _ ⟨z,hz,rfl⟩ t ht
    have hu : x*t ∈ A := ht.2
    change x*z*t ∈ A*B
    rw [mul_right_comm]
    exact mul_mem_mul hu hz
  · have he : D.map T = A ⊓ B.map T := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨hv.2,⟨v,hv.1,rfl⟩⟩
      rintro ⟨h,⟨v,hv,rfl⟩⟩
      exact ⟨v,⟨hv,h⟩,rfl⟩
    have hh := Submodule.finrank_sup_add_finrank_inf_eq A (B.map T)
    rw [← he,show finrank K (D.map T) = finrank K D from e.finrank_map_eq D,
      show finrank K (B.map T) = finrank K B from e.finrank_map_eq B] at hh
    exact hh
  by_contra! h
  have he : D = B := Submodule.eq_of_le_of_finrank_le inf_le_left h
  have hh : y ∈ D := he.symm ▸ hy
  exact hn hh.2

end Septic.Price
