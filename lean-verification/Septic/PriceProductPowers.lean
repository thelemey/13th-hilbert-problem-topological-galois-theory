import Septic.PriceProductGrowth

/-! Записка 58. §8. Рост последовательных степеней до заполнения поля. -/
namespace Septic.Price
open Module Submodule
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {A B : Submodule K L}

omit [FiniteDimensional K L] in
theorem one_in_power (ha : (1:L) ∈ A) (i : ℕ) : (1:L) ∈ A^i := by
  induction i with
  | zero => rw [pow_zero];exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  | succ i ih => rw [pow_succ];exact left_subproduct _ ha ih

theorem power_growth (h : NoMiddle K L) (ha : (1:L) ∈ A) {r : ℕ}
    (hr : 2 ≤ r) (hd : r ≤ finrank K A) (i : ℕ) :
    min (finrank K L) ((i+1)*(r-1)+1) ≤ finrank K ↥(A^(i+1)) := by
  induction i with
  | zero => rw [zero_add,one_mul,pow_one];omega
  | succ i ih =>
    rw [pow_succ A (i+1)]
    by_cases ht : A^(i+1)*A = ⊤
    · rw [ht,finrank_top];exact min_le_left _ _
    have hl := product_growth h (one_in_power ha (i+1)) ha ht
    rw [Nat.succ_mul]
    omega

end Septic.Price
