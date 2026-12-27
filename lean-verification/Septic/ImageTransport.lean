import Septic.FractionOrbit
import Septic.CommonOrbit
import Septic.TargetGenus

/-! Записка 45. Образ семёрки под рациональной функцией определён
над расширенной базой и наследует действие группы. -/
namespace Septic
open IntermediateField Polynomial Module
open scoped IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E B : IntermediateField k Ω} {L : IntermediateField K Ω}
    {M : IntermediateField B Ω} {π : A7 ≃* (M ≃ₐ[B] M)}
    {x y : Label → M} {z : Label → Ω} {P Q : E[X]}

theorem FractionValues.transport (h : FractionValues P Q (M.val ∘ x) z)
    (hle : E ≤ B) (hx : PermutesSeven π x) :
    ∃ t : Label → M, PermutesSeven π t ∧ M.val ∘ t = z := by
  let f (R : E[X]) (i : Label) := aeval (x i) (R.map (inclusion hle).toRingHom)
  have he (R : E[X]) (i : Label) : M.val (f R i) = aeval ((M.val ∘ x) i) R := by
    unfold f
    rw [← aeval_algHom_apply,aeval_def,eval₂_map]
    rfl
  refine ⟨fun i => f P i / f Q i,fun g i => ?_,funext fun i => ?_⟩
  · simp only [f,map_div₀,← aeval_algHom_apply,hx g i]
  · rw [Function.comp_apply,map_div₀,he,he,div_eq_iff (h.1 i),mul_comm,h.2]

theorem outside_of_rank (hx : PermutesSeven π x) (hz : crossRank k (M.val ∘ x) = 2) :
    (x 0 : Ω) ∉ B := by
  intro ha
  let a : B := ⟨_,ha⟩
  have he : x 0 = algebraMap B M a := Subtype.ext rfl
  have hc (i : Label) : x i = x 0 := by
    obtain ⟨g,hg⟩ := moveLabel 0 i
    rw [← hg,← hx g 0,he,AlgEquiv.commutes]
  have hu : crossField k (M.val ∘ x) = ⊥ := by
    apply eq_bot_iff.mpr
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    simp [normalized,cross,hc]
  unfold crossRank at hz
  rw [hu,trdeg_eq_zero] at hz
  exact (by norm_num : (0 : Cardinal) ≠ 2) hz

theorem FractionValues.square_root_form [CharZero Ω] [IsAlgClosed Ω]
    {t : Label → Ω} (h : FractionValues P Q t z)
    (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2) (hz : z 0 ∉ E) :
    AfterSquareRoot E (t 0) (z 0) := by
  let c (A : E[X]) (i : ℕ) := (A.coeff i : Ω)
  have he (A : E[X]) (hd : A.natDegree ≤ 2) :
      aeval (t 0) A = c A 2*t 0^2+c A 1*t 0+c A 0 := by
    rw [aeval_eq_sum_range' (show A.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ,Algebra.smul_def,c]
    ring
  apply quadratic_denominator (P.coeff 2).property (P.coeff 1).property (P.coeff 0).property
    (Q.coeff 2).property (Q.coeff 1).property (Q.coeff 0).property hz
  · exact (he Q hq) ▸ h.1 0
  · change z 0 = (c P 2*t 0^2+c P 1*t 0+c P 0)/(c Q 2*t 0^2+c Q 1*t 0+c Q 0)
    rw [← he P hp,← he Q hq,eq_div_iff (h.1 0),mul_comm,h.2]

end Septic
