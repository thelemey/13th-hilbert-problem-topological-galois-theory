import Septic.NinetyLength
import Septic.NinetyOrbits

/-! Записка 52. Системы столбцов с заданными ограничениями над конечными точками и бесконечностью. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}

def Twist (B : Layers l s) (n : ℤ) (u : ι → M) : Prop :=
  (∀ w : Place k M, w.val s ≤ 1 → BoundedAt w (-B.coeff w.val) u) ∧
  ∀ w : Place k M, 1 < w.val s → BoundedAt w (5-7*n) u

structure Frame (B : Layers l s) (V : Submodule k⟮s⟯ (ι → M))
    (d : ι → ℤ) (A : Matrix ι ι M) : Prop where
  independent : A.det ≠ 0
  member : ∀ i, A.col i ∈ V
  bounds : ∀ i, Twist B (d i) (A.col i)

theorem Layers.pole_coeff (B : Layers l s) (hw : 1 < w.val s) : B.coeff w.val = -5 := by
  have hh : w.val ∈ B.seven := (B.seven_mem _).mpr ⟨w.property,order_of_pole _ hw⟩
  have ht : w.val ∉ B.two := fun h => hw.not_ge (B.two_mem.integral h)
  have hf : w.val ∉ B.four := fun h => hw.not_ge (B.four_mem.integral h)
  simp [coeff,hh,ht,hf]

theorem Layers.finite_coeff (B : Layers l s) (hw : w.val s ≤ 1) : 0 ≤ B.coeff w.val := by
  have hh : w.val ∉ B.seven := fun h =>
    ((B.seven_mem _).mp h).2.not_ge (order_nonneg _ hw)
  unfold coeff
  rw [if_neg hh]; split_ifs <;> decide

omit [DecidableEq ι] [Fintype ι] in
theorem Twist.section (ht : Twist B 0 u) (i : ι) : u i ∈ B.sections := by
  intro w
  rcases le_or_gt (w.val s) 1 with hw | hw
  · simpa only [AtLeast,neg_neg] using ht.1 w hw i
  rw [B.pole_coeff hw]
  simpa only [AtLeast,mul_zero,sub_zero] using ht.2 w hw i

theorem Frame.nonzero (F : Frame B V d A) (j : ι) : ∃ i, A i j ≠ 0 := by
  by_contra! h
  exact F.independent (det_eq_zero_of_column_eq_zero j h)

theorem Frame.section (F : Frame B V d A) (hj : d j = 0) :
    ∃ x ∈ B.sections, x ≠ 0 := by
  obtain ⟨i,hi⟩ := F.nonzero j
  have hh := F.bounds j
  rw [hj] at hh
  exact ⟨_,hh.section i,hi⟩

end Septic.Ninety
