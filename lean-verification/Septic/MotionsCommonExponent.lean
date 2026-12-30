import Septic.MotionsJoint

/-! Записка 61. §4. Общий делитель показателей и группа постоянных растяжений, сохраняющих два многочлена. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

noncomputable def commonExp (P Q : M[X]) : ℕ :=
  (P.support ∪ Q.support).gcd id

theorem common_pos (hp : 0 < P.natDegree) (Q : M[X]) : 0 < commonExp P Q := by
  apply Nat.pos_of_ne_zero
  apply Finset.gcd_ne_zero_iff.mpr
  exact ⟨P.natDegree,Finset.mem_union.mpr (Or.inl (mem_support_iff.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)))),hp.ne'⟩

theorem scale_support (hz : Transcendental M z) {c : M}
    (he : aeval (algebraMap M Ω c * z) P = aeval z P)
    {i : ℕ} (hi : i ∈ P.support) : c^i = 1 := by
  have hh : P.comp (C c * X) = P := by
    apply transcendental_iff_injective.mp hz
    rw [aeval_comp,map_mul,aeval_C,aeval_X,he]
  apply mul_left_cancel₀ (mem_support_iff.mp hi)
  rw [← scale_coeff,hh,mul_one]

theorem scale_common (hz : Transcendental M z) {c : M}
    (he : aeval (algebraMap M Ω c * z) P = aeval z P)
    (hf : aeval (algebraMap M Ω c * z)⁻¹ Q = aeval z⁻¹ Q) : c^(commonExp P Q) = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply Finset.dvd_gcd
  intro i hi
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rcases Finset.mem_union.mp hi with h|h
  · exact scale_support hz he h
  have ht : Transcendental M z⁻¹ := fun ha => hz (by simpa using ha.inv)
  rw [mul_inv,← map_inv₀] at hf
  have hh := scale_support ht hf h
  rwa [inv_pow,inv_eq_one] at hh

theorem power_eval_mem {K : IntermediateField M Ω} {e : ℕ} (hz : z^e ∈ K)
    (hp : ∀ i ∈ P.support, e ∣ i) : aeval z P ∈ K := by
  rw [aeval_eq_sum_range]
  apply K.sum_mem
  intro i _
  by_cases hi : P.coeff i = 0
  · rw [hi,zero_smul];exact zero_mem _
  obtain ⟨a,rfl⟩ := hp i (mem_support_iff.mpr hi)
  rw [Algebra.smul_def,pow_mul]
  exact mul_mem (K.algebraMap_mem _) (pow_mem hz _)

end Septic.Motions
