import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 61, §6. Инвариантная проективная точка коэффициентов
определяет монический многочлен над полем неподвижных элементов. -/
namespace Septic.LinearSection
open Polynomial IntermediateField
variable {K M G : Type} [Field K] [Field M] [Algebra K M] [Group G]
    {γ : G →* (M ≃ₐ[K] M)} {P : M[X]}

def FixedClass (γ : G →* (M ≃ₐ[K] M)) (P : M[X]) : Prop :=
  ∀ g, ∃ t : M, t ≠ 0 ∧ ∀ i : ℕ, 0 < i → γ g (P.coeff i) = t*P.coeff i

theorem fixed_ratio (hc : FixedClass γ P) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    P.coeff i / P.coeff j ∈ fixedField γ.range := by
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht,he⟩ := hc g
  rw [map_div₀,he i hi,he j hj,mul_div_mul_left _ _ ht]

theorem descend (hc : FixedClass γ P) (hp : 0 < P.natDegree) :
    ∃ Q : (fixedField γ.range)[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      Q.coeff 0 = 0 ∧ Q.map (algebraMap (fixedField γ.range) M) =
        (P-C (P.coeff 0))*C P.leadingCoeff⁻¹ := by
  let A := P-C (P.coeff 0)
  have hn : A ≠ 0 := by
    intro hz
    have he : A.natDegree = P.natDegree := natDegree_sub_C
    rw [hz,natDegree_zero] at he
    exact hp.ne he
  have hl : A.leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff,show A.natDegree = P.natDegree from natDegree_sub_C]
    simp [A,coeff_C,hp.ne']
  let φ := algebraMap (fixedField γ.range) M
  have hq : A*C A.leadingCoeff⁻¹ ∈ lifts φ := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_mul_C,hl]
    by_cases hz : i = 0
    · subst i; exact ⟨0,by simp [A]⟩
    have he : A.coeff i = P.coeff i := by simp [A,coeff_C,hz]
    rw [he,← div_eq_mul_inv]
    exact ⟨⟨_,fixed_ratio hc (Nat.pos_of_ne_zero hz) hp⟩,rfl⟩
  obtain ⟨Q,he⟩ := (mem_lifts _).mp hq
  refine ⟨Q,?_,?_,?_,by rw [hl] at he; exact he⟩
  · rw [← monic_map_iff (f := φ),he]
    exact monic_mul_leadingCoeff_inv hn
  · rw [← natDegree_map (p := Q) φ,he,natDegree_mul_leadingCoeff_inv _ hn]
    exact natDegree_sub_C
  · apply φ.injective
    rw [map_zero,← coeff_map,he,coeff_mul_C]
    simp [A]

theorem same_class {E : Type} [Field E] [Algebra E M] {Q : E[X]}
    (hp : 0 < P.natDegree)
    (he : Q.map (algebraMap E M) = (P-C (P.coeff 0))*C P.leadingCoeff⁻¹) (x y z : M) :
    (aeval z Q - aeval x Q)/(aeval y Q - aeval x Q) =
      (P.eval z - P.eval x)/(P.eval y - P.eval x) := by
  have hn : P.leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp))
  have hs (u : M) : aeval u Q = (P.eval u - P.coeff 0)*P.leadingCoeff⁻¹ := by
    rw [← eval_map_algebraMap,he,eval_mul,eval_C,eval_sub,eval_C]
  rw [hs,hs,hs,← sub_mul,← sub_mul,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right,mul_div_mul_right _ _ hn]

end Septic.LinearSection
