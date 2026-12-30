import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Записка 58. §§3–4. Число проективных матриц и знак представителя. -/
namespace Septic.Price
open Matrix
namespace Plane
namespace Projective

abbrev F := ZMod 7
abbrev S := Matrix.SpecialLinearGroup (Fin 2) F
abbrev Q := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩

def code (A : S) : F × F × F := (A 0 0,A 0 1,if A 0 0 = 0 then A 1 1 else A 1 0)

theorem code_inj : Function.Injective code := by
  intro A B he
  simp only [code,Prod.mk.injEq] at he
  obtain ⟨ha,hb,hc⟩ := he
  have hx : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := (det_fin_two A.val).symm.trans A.property
  have hy : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := (det_fin_two B.val).symm.trans B.property
  rw [ha,hb] at hx
  rw [ha] at hc
  suffices h : A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact h.1 | exact h.2
  split_ifs at hc with h
  · have hn : B 0 1 ≠ 0 := by
      intro hz
      rw [h,hz,zero_mul,zero_mul,sub_zero] at hy
      exact zero_ne_one hy
    refine ⟨mul_left_cancel₀ hn ?_,hc⟩
    rw [hc] at hx
    linear_combination hy - hx
  refine ⟨hc,mul_left_cancel₀ h ?_⟩
  rw [hc] at hx
  linear_combination hx - hy

theorem sl_bound : Nat.card S ≤ 343 := by
  have h := Nat.card_le_card_of_injective code code_inj
  have hf : Nat.card F = 7 := by rw [Nat.card_eq_fintype_card];exact ZMod.card 7
  rw [Nat.card_prod,Nat.card_prod,hf] at h
  exact h

theorem neg_center : (-1 : S) ∈ Subgroup.center S := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  rw [mul_neg,neg_mul,mul_one,one_mul]

theorem center_bound : 2 ≤ Nat.card (Subgroup.center S) := by
  have hn : (-1:S) ≠ 1 := by
    intro h
    have hh := congrArg (fun A : S => A 0 0) h
    change (-(1 : Matrix (Fin 2) (Fin 2) F)) 0 0 = (1 : Matrix (Fin 2) (Fin 2) F) 0 0 at hh
    simp only [Matrix.neg_apply,Matrix.one_apply_eq] at hh
    exact (by decide : (-1:F) ≠ 1) hh
  haveI : Nontrivial (Subgroup.center S) :=
    ⟨⟨⟨-1,neg_center⟩,1,fun h => hn (congrArg Subtype.val h)⟩⟩
  letI := Fintype.ofFinite (Subgroup.center S)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

theorem psl_bound : Nat.card Q ≤ 171 := by
  have h := (Subgroup.center S).index_mul_card
  rw [Subgroup.index_eq_card] at h
  have he := Nat.mul_le_mul_left (Nat.card Q) center_bound
  change Nat.card Q * Nat.card (Subgroup.center S) = _ at h
  rw [h] at he
  have := sl_bound
  omega

def project : S →* Q := QuotientGroup.mk' (Subgroup.center S)

theorem same_sign {A B : S} (h : A.val = B.val ∨ A.val = -B.val) :
    project A = project B := by
  rcases h with h|h
  · rw [show A = B from Subtype.ext h]
  have hn : A = -B := Subtype.ext h
  have he : project (-1) = 1 := (QuotientGroup.eq_one_iff _).mpr neg_center
  rw [hn,← show (-1:S) * B = -B by rw [neg_mul,one_mul],map_mul,he,one_mul]

end Projective

end Plane

end Septic.Price
