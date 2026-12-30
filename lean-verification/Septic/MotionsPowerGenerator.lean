import Septic.MotionsCommonFiber
import Septic.MotionsFunctionDegree

/-! Записка 61. §4. Точный образующий совместного поля для любых двух многочленов с противоположными полюсами. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem power_generator [CharZero M] [IsAlgClosed Ω] (hz : Transcendental M z)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) :
    M⟮aeval z P, aeval z⁻¹ Q⟯ = M⟮z^commonExp P Q⟯ := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap M Ω).injective
  apply le_antisymm _ (adjoin_simple_le_iff.mpr (power_in_joint hz hp hq))
  have hm := mem_adjoin_simple_self M (z^commonExp P Q)
  apply adjoin_le_iff.mpr
  rintro a (rfl|ha)
  · exact power_eval_mem hm fun i hi => Finset.gcd_dvd (f:=id)
      (Finset.mem_union.mpr (Or.inl hi))
  obtain rfl := Set.mem_singleton_iff.mp ha
  have hh : z⁻¹ ^ commonExp P Q ∈ M⟮z^commonExp P Q⟯ := by rw [inv_pow];exact inv_mem hm
  exact power_eval_mem hh fun i hi => Finset.gcd_dvd (f:=id)
    (Finset.mem_union.mpr (Or.inr hi))

theorem common_degree [CharZero M] [IsAlgClosed Ω] (hz : Transcendental M z)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) :
    let K := M⟮aeval z P, aeval z⁻¹ Q⟯
    finrank K K⟮z⟯ = commonExp P Q := by
  dsimp only
  rw [power_generator hz hp hq]
  have he := polynomial_degree hz (P:=X^(commonExp P Q))
    (by rw [natDegree_X_pow];exact common_pos hp Q)
  rwa [natDegree_X_pow,map_pow,aeval_X] at he

theorem common_one {i : ℕ} (h₁ : P.coeff i ≠ 0) (h₂ : P.coeff (i+1) ≠ 0) (Q : M[X]) :
    commonExp P Q = 1 := by
  have h (j : ℕ) (hj : P.coeff j ≠ 0) : commonExp P Q ∣ j :=
    Finset.gcd_dvd (f:=id) (Finset.mem_union.mpr (Or.inl (mem_support_iff.mpr hj)))
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (h i h₁)).mp (h (i+1) h₂))

end Septic.Motions
