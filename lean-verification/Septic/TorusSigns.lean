import Septic.DifferentialCriterion
import Mathlib.Data.ZMod.Basic

/-! Записка 57. §2. Независимость произвольного выбора радикалов. Различимость всех знаковых сумм. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def signed (b : ZMod 2) (z : Ω) : Ω := if b = 0 then z else -z

def twist (e : Bits n) (y : Fin n → Ω) : Fin n → Ω := fun i => signed (e i) (y i)

noncomputable def wave (y : Fin n → Ω) (e : Bits n) : Ω := ∑ i, twist e y i

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b;decide

theorem signed_add (a b : ZMod 2) (z : Ω) : signed (a+b) z = signed a (signed b z) := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [signed,show (1:ZMod 2)+1 = 0 by decide]

theorem signed_map {M : Type} [Field M] (j : Ω →+* M) (b : ZMod 2) (z : Ω) :
    j (signed b z) = signed b (j z) := by unfold signed;split <;> simp

theorem twist_sq (e : Bits n) (y : Fin n → Ω) (i : Fin n) : twist e y i ^ 2 = y i ^ 2 := by
  unfold twist signed
  split <;> simp

theorem signed_injective [CharZero Ω] (z : Ω) (hz : z ≠ 0) :
    Function.Injective (fun b => signed b z) := by
  intro a b h
  have hn : z ≠ -z := by
    intro he
    exact (mul_ne_zero (show (2:Ω) ≠ 0 by norm_num) hz) (by linear_combination he)
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [signed,hn,Ne.symm hn] at h ⊢

variable [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

include hi hy

omit [CharZero Ω] in
theorem radical_ne (i : Fin n) : y i ≠ 0 := by
  intro he
  apply hi.transcendental i
  rw [← hy i,he,zero_pow (by decide : 2 ≠ 0)]
  exact isAlgebraic_zero

theorem radical_independent : AlgebraicIndependent k y := by
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  refine independent_of_coordinates ⟨fun i => (2*y i) • d i,?_⟩
  intro i j
  have he : 2*y i*d j (y i) = if i = j then 1 else 0 := by
    rw [← hd,← hy,pow_two,Derivation.leibniz,smul_eq_mul]
    ring
  rw [Derivation.smul_apply,smul_eq_mul]
  by_cases hij : i = j
  · subst j
    exact he
  rw [if_neg hij] at he ⊢
  rw [(mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (radical_ne hi hy _)),mul_zero]

theorem wave_injective : Function.Injective (wave y) := by
  obtain ⟨d,hd⟩ := coordinates_of_independent (radical_independent hi hy)
  have he (e : Bits n) (i : Fin n) : d i (wave y e) = signed (e i) (1:Ω) := by
    rw [wave,map_sum,sum_eq_single i]
    · unfold twist signed
      split <;> simp [hd]
    · intro j _ hj
      unfold twist signed
      split <;> simp [hd,hj]
    simp
  intro e f h
  funext i
  exact signed_injective 1 one_ne_zero ((he e i).symm.trans (by rw [h,he]))

end Septic.Torus
