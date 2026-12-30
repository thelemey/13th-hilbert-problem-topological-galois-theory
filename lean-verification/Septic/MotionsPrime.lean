import Septic.MotionsFunctionDegree

/-! Записка 61. §§4,8. Промежуточные поля простого расширения и замена переменной её обратной. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem prime_generator {K : IntermediateField M Ω} (hp : Nat.Prime (finrank K K⟮z⟯))
    (hb : b ∈ K⟮z⟯) (hn : b ∉ K) : K⟮b⟯ = K⟮z⟯ := by
  letI : FiniteDimensional K K⟮z⟯ := FiniteDimensional.of_finrank_pos hp.pos
  have he := adjoin_simple_le_iff.mpr hb
  apply IntermediateField.eq_of_le_of_finrank_eq he
  rcases (Nat.dvd_prime hp).mp (finrank_dvd_of_le_right he) with h|h
  · have hh := mem_adjoin_simple_self K b
    rw [IntermediateField.finrank_eq_one_iff.mp h] at hh
    obtain ⟨a,ha⟩ := mem_bot.mp hh
    exact (hn (ha ▸ a.property)).elim
  exact h

theorem inverse_adjoin (M : Type) [Field M] [Algebra M Ω] (z : Ω) : M⟮z⁻¹⟯ = M⟮z⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self M z))
  apply adjoin_simple_le_iff.mpr
  simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self M z⁻¹)

theorem eval_mem (K : IntermediateField M Ω) (z : Ω) (P : M[X]) : aeval z P ∈ K⟮z⟯ := by
  have he : M⟮z⟯ ≤ K⟮z⟯.restrictScalars M := adjoin_simple_le_iff.mpr
    (mem_adjoin_simple_self K z)
  exact he (algebra_adjoin_le_adjoin M _ (Polynomial.aeval_mem_adjoin_singleton _ _))

end Septic.Motions
