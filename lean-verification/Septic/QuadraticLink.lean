import Septic.CommonRatio
import Septic.SingularStage
import Septic.TraceBasis

/-! Записка 41, лемма 5. Общая дробь степени не выше двух над
расширением степени не выше трёх. Полевой результат отделён от
утверждения о допустимости продолжения данной башни. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {A : IntermediateField E Ω} [FiniteDimensional E A]
    (ha : finrank E A = 7) {x y : A}
    (hx : x ∉ (⊥ : IntermediateField E A)) (hy : y ∉ (⊥ : IntermediateField E A))

include ha hx in
theorem three_powers_after (B : IntermediateField E Ω) [FiniteDimensional E B]
    (hb : finrank E B ≤ 3) : LinearIndependent B (fun i : Fin 3 => (x : Ω)^i.val) := by
  have hd : (minpoly E (x : Ω)).natDegree = 7 :=
    (congrArg Polynomial.natDegree (minpoly.algHom_eq A.val A.val.injective x)).trans (generates_seven E ha hx)
  have he : IsAlgebraic E (x : Ω) := ((IsIntegral.of_finite E x).map A.val).isAlgebraic
  have hi : IsIntegral B (x : Ω) := (he.tower_top B).isIntegral
  let T := B⟮(x : Ω)⟯
  letI : FiniteDimensional B T := IntermediateField.adjoin.finiteDimensional hi
  letI := FiniteDimensional.trans E B T
  have hl : E⟮(x : Ω)⟯ ≤ T.restrictScalars E :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self B (x : Ω))
  have hr : 7 ≤ finrank E T := by
    rw [← hd,← IntermediateField.adjoin.finrank he.isIntegral]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion hl).toLinearMap) (inclusion hl).injective
  have hh : 3 ≤ (minpoly B (x : Ω)).natDegree := by
    rw [← IntermediateField.adjoin.finrank hi]
    change 3 ≤ finrank B T
    rw [← finrank_mul_finrank E B T] at hr
    by_contra! h
    exact (by decide : ¬7 ≤ 3*2) (hr.trans (Nat.mul_le_mul hb (show finrank B T ≤ 2 by omega)))
  exact (linearIndependent_pow (K := B) (x : Ω)).comp (Fin.castLE hh) (Fin.castLE_injective hh)

include ha hx hy in
theorem quadratic_link [CharZero E] [IsAlgClosed Ω] :
    ∃ B : IntermediateField E Ω, FiniteDimensional E B ∧ finrank E B ≤ 3 ∧
      CommonRatio B (x : Ω) (y : Ω) := by
  obtain ⟨z,a,b,c,h,hs⟩ := singular_cubic ha x y
  let B := E⟮z⟯
  obtain ⟨hi,hb⟩ := cubic_bound a b c h
  letI : FiniteDimensional E B := IntermediateField.adjoin.finiteDimensional hi
  exact ⟨B,inferInstance,hb,common_of_singular (three_powers_after ha hx B hb)
    (three_powers_after ha hy B hb) hs⟩

section Stage
variable {k : Type} [Field k] [Algebra k Ω] {K F : IntermediateField k Ω}
    {L : IntermediateField K Ω}

theorem quadratic_link_stage [CharZero Ω] [IsAlgClosed Ω] [IsGalois K L] (s : FullStage L F)
    (π : A7 ≃* (stageField L F ≃ₐ[F] stageField L F))
    {D : IntermediateField F Ω} [FiniteDimensional F D] (hd : finrank F D = 7)
    {u v : D} (hu : u ∉ (⊥ : IntermediateField F D)) (hv : v ∉ (⊥ : IntermediateField F D)) :
    ∃ B : IntermediateField F Ω, FullStage L (B.restrictScalars k) ∧
      Step F (B.restrictScalars k) ∧ FiniteDimensional F B ∧ finrank F B ≤ 3 ∧
      CommonRatio B (u : Ω) (v : Ω) := by
  obtain ⟨B,hs,hb,hm,hl,hr⟩ := singular_stage s π hd u v
  exact ⟨B,hs,hb,hm,hl,common_of_singular (three_powers_after hd hu B hl)
    (three_powers_after hd hv B hl) hr⟩

end Stage
end Septic
