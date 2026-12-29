import Septic.RelativeHurwitz

/-! Записка 49, §7. Следствия для собственного подрасширения полей функций. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K] [IsScalarTower F M K]
    {w : Valuation K ℤᵐ⁰} {D : Derivation F K K}

open Module

variable [CharZero F] [CharZero M] [CharZero K] [IsAlgClosed F] (h : CurveField F M)
    (hK : CurveField F K)
include h hK

theorem CurveField.double_bound (hn : ¬ Function.Surjective (algebraMap M K)) :
    2 ≤ finrank M K ∧ 2 * gapGenus F M ≤ gapGenus F K + 1 := by
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨x,hx,_⟩ := moving_transcendental hd
  let j := IsScalarTower.toAlgHom F M K
  have hx' : Transcendental F (algebraMap M K x) := fun h =>
    hx ((isAlgebraic_algHom_iff j j.injective).mp h)
  letI := finite_parameter hK.fg hK.trdeg hx'
  have hp := finrank_pos (R := F⟮algebraMap M K x⟯) (M := K)
  rw [parameter_degree_mul] at hp
  have ht := Nat.pos_of_mul_pos_left hp
  have he : finrank M K ≠ 1 := by
    intro he
    apply hn
    intro y
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' (1:K) one_ne_zero).mp he y
    rw [Algebra.smul_def,mul_one] at ha
    exact ⟨a,ha⟩
  have hh : 2 ≤ finrank M K := by omega
  refine ⟨hh,?_⟩
  by_cases hg : gapGenus F M = 0
  · omega
  have h₀ : (0:ℤ) ≤ 2 * (gapGenus F M:ℤ) - 2 := by omega
  have hl := (mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ finrank M K by omega) h₀).trans
    (h.hurwitz_bound hK)
  omega

omit [Algebra M K] [IsScalarTower F M K] in
theorem CurveField.strict_bound (j : M →ₐ[F] K) (hn : ¬ Function.Surjective j) :
    2 * gapGenus F M ≤ gapGenus F K + 1 := by
  letI : Algebra M K := j.toRingHom.toAlgebra
  letI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  exact (h.double_bound hK hn).2

end Septic
