import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Operations

/-! Записка 62. §6. Один шаг формального обращения по фильтрации идеала. -/
namespace Septic.QuarticMotion
open Matrix Finset
open scoped Classical
variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
    {J : Ideal A} {a x y z : I → A} {L : Matrix I I A} {F : (I → A) → I → A}

def inside (J : Ideal A) (x : I → A) := ∀ i, x i ∈ J

omit [Fintype I] [DecidableEq I] in
theorem inside.add (hx : inside J x) (hy : inside J y) : inside J (x+y) :=
  fun i => add_mem (hx i) (hy i)

omit [Fintype I] [DecidableEq I] in
theorem inside.sub (hx : inside J x) (hy : inside J y) : inside J (x-y) :=
  fun i => sub_mem (hx i) (hy i)

omit [Fintype I] [DecidableEq I] in
theorem inside.zero (J : Ideal A) : inside J (0 : I → A) := fun _ => zero_mem _

omit [Fintype I] [DecidableEq I] in
theorem inside.first {n : ℕ} (hx : inside (J^(n+1)) x) : inside J x :=
  fun i => Ideal.pow_le_self (Nat.succ_ne_zero n) (hx i)

omit [DecidableEq I] in
theorem inside.apply_matrix (hx : inside J x) (L : Matrix I I A) : inside J (L *ᵥ x) :=
  fun i => J.sum_mem fun j _ => Ideal.mul_mem_left J (L i j) (hx j)

def FirstApprox (J : Ideal A) (a : I → A) (F : (I → A) → I → A) (L : Matrix I I A) :=
  ∀ (x z : I → A) (n : ℕ), inside J (x-a) → inside J (z-a) → inside (J^(n+1)) (x-z) →
    inside (J^(n+1+1)) (F x - F z - L *ᵥ (x-z))

theorem FirstApprox.solve_mod (h : FirstApprox J a F L) (hl : IsUnit L)
    (hy : inside J (F a-y)) (n : ℕ) :
    ∃ x, inside J (x-a) ∧ inside (J^(n+1)) (F x-y) := by
  induction n with
  | zero =>
    exact ⟨a,by rw [sub_self];exact inside.zero _,by simpa only [zero_add,pow_one] using hy⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨U,rfl⟩ := hl
    let d := (↑(U⁻¹) : Matrix I I A) *ᵥ (F z-y)
    have hd : inside (J^(n+1)) d := he.apply_matrix _
    have hx : inside J (z-d-a) := by
      rw [sub_right_comm]
      exact hz.sub hd.first
    refine ⟨z-d,hx,?_⟩
    have hu := h (z-d) z n hx hz (by
      rw [sub_right_comm,sub_self]
      exact (inside.zero _).sub hd)
    have ht : (↑U : Matrix I I A) *ᵥ d = F z - y := by
      unfold d
      rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    rw [show z-d-z = -d by abel,mulVec_neg,ht] at hu
    convert hu using 1
    abel

end Septic.QuarticMotion
