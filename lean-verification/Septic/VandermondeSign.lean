import Septic.Triples
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 39, §1. Знак определителя Вандермонда. Дискриминант
унитарного многочлена записан произведением по всем парам корней. -/
namespace Septic
open Equiv

variable {F L : Type} [Field F] [Field L]

noncomputable def delta (x : Label → F) := (Matrix.vandermonde x).det

noncomputable def rootDiscriminant (x : Label → F) :=
  ∏ i : Label, ∏ j ∈ Finset.Ioi i, (x j - x i)^2

theorem delta_sq (x : Label → F) : delta x ^ 2 = rootDiscriminant x := by
  simp only [delta,Matrix.det_vandermonde,rootDiscriminant,Finset.prod_pow]

theorem delta_ne_zero {x : Label → F} (hi : Function.Injective x) : delta x ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr hi

theorem map_delta (φ : F →+* L) (x : Label → F) :
    φ (delta x) = delta (φ ∘ x) := by
  unfold delta
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

theorem delta_permute (x : Label → F) (g : Perm Label) :
    delta (x ∘ g) = (g.sign.val : F) * delta x := by
  have he : Matrix.vandermonde (x ∘ g) = (Matrix.vandermonde x).submatrix g id := by
    ext i j
    rfl
  rw [delta,he,Matrix.det_permute]
  rfl

theorem delta_even (x : Label → F) {g : Perm Label} (hg : g ∈ A7) :
    delta (x ∘ g) = delta x := by
  rw [delta_permute,Perm.mem_alternatingGroup.mp hg]
  simp

theorem delta_fixed_iff [CharZero F] {x : Label → F} (hi : Function.Injective x)
    (g : Perm Label) : delta (x ∘ g) = delta x ↔ g ∈ A7 := by
  refine ⟨?_,delta_even x⟩
  intro he
  rw [delta_permute] at he
  have hh : (g.sign.val : F) = 1 :=
    mul_right_cancel₀ (delta_ne_zero hi) (he.trans (one_mul _).symm)
  exact Perm.mem_alternatingGroup.mpr (Units.ext (Int.cast_injective (α := F)
    (by simpa using hh)))

theorem discriminant_invariant (x : Label → F) (g : Perm Label) :
    rootDiscriminant (x ∘ g) = rootDiscriminant x := by
  rw [← delta_sq,← delta_sq,delta_permute,mul_pow]
  rcases Int.units_eq_one_or g.sign with he|he <;> simp [he]

end Septic
