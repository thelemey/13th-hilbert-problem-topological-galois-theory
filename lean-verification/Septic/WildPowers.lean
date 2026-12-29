import Septic.WildCurve

/-! Записка 56. §3. Итерации Фробениуса в одномерном поле и их точные индексы. -/
namespace Septic.Wild
open Finset Module Frobenius Polynomial IntermediateField Descent
open scoped Classical WithZero IntermediateField
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [CharP L 17] [IsAlgClosed k]
    (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def level (k L : Type) [Field k] [Field L] [Algebra k L] [CharP L 17] [IsAlgClosed k] :
    ℕ → IntermediateField k L
  | 0 => ⊤
  | n+1 => powers (level k L n)

theorem mem_level {x : L} {n : ℕ} : x ∈ level k L n ↔ ∃ z : L, z^(17^n) = x := by
  induction n generalizing x with
  | zero => simp [level]
  | succ n ih =>
    rw [level,mem_powers]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := ih.mp hy
      exact ⟨z,by rw [pow_succ (17:ℕ) n,pow_mul]⟩
    rintro ⟨z,rfl⟩
    exact ⟨_,ih.mpr ⟨z,rfl⟩,by rw [pow_succ (17:ℕ) n,pow_mul]⟩

include H in
theorem level_rank (n : ℕ) : finrank (level k L n) L = 17^n := by
  induction n with
  | zero => rw [level,IntermediateField.finrank_top,pow_zero]
  | succ n ih =>
    have he := degree_mul (powers_mono (show level k L n ≤ ⊤ from le_top)) le_top
    obtain ⟨x,hx⟩ := has_coordinate H
    rw [powers_degree (show level k L n ≤ ⊤ from le_top),degree_to_top,
      degree_to_top,rank_seventeen H (outside hx)] at he
    rw [level,← degree_to_top,← he,ih,pow_succ]

variable [CharP K 17] [FiniteDimensional K L] [IsPurelyInseparable K L]

omit [CharP L 17] in
theorem power_down {m : ℕ} (hr : finrank K L = 17^m) (x : L) :
    ∃ a : K, algebraMap K L a = x^(17^m) := by
  obtain ⟨n,y,he⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K 17 x
  have hn := minpoly.natDegree_le (K:=K) x
  rw [he,natDegree_X_pow_sub_C,hr] at hn
  have hu := (pow_le_pow_iff_right₀ (by decide : 1 < (17:ℕ))).mp hn
  have hx := minpoly.aeval K x
  rw [he,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at hx
  refine ⟨y^(17^(m-n)),?_⟩
  rw [map_pow,← hx,← pow_mul,← pow_add,Nat.add_sub_of_le hu]

end Septic.Wild
