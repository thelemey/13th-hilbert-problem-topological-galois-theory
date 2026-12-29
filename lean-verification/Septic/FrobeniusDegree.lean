import Septic.StageDegrees
import Septic.CurveSupport
import Mathlib.FieldTheory.KummerPolynomial

/-! Записка 54. §5. Снятие общей семнадцатой степени уменьшает степень расширения над полем одного параметра. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem power_inj : Function.Injective (fun y : R => y^17) := (frobenius R 17).injective

omit [CharP R 17] in
theorem not_in_power (hx : Transcendental k x) : x ∉ k⟮x^17⟯ := by
  intro h
  obtain ⟨a,b,he⟩ := (mem_adjoin_simple_iff k x).mp h
  have hn : aeval (x^17) b ≠ 0 := by
    intro hn
    rw [hn,div_zero] at he
    exact hx (he.symm ▸ isAlgebraic_zero)
  have hp : b.comp (X^17) ≠ 0 := by
    intro hh
    apply hn
    simpa only [aeval_comp,map_pow,aeval_X,map_zero] using congrArg (aeval x) hh
  have hh : X*b.comp (X^17) = a.comp (X^17) := by
    apply transcendental_iff_injective.mp hx
    simpa only [map_mul,aeval_X,aeval_comp,map_pow] using (eq_div_iff hn).mp he
  have hd := congrArg natDegree hh
  rw [natDegree_mul X_ne_zero hp,natDegree_X,natDegree_comp,natDegree_comp,natDegree_X_pow] at hd
  omega

theorem minpoly_p (hp : x^17 ∈ A) (hn : x ∉ A) :
    minpoly A x = X^17 - C (⟨x^17,hp⟩ : A) := by
  symm
  refine minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 17) ?_) ?_
    (monic_X_pow_sub_C _ (by decide))
  · intro b h
    have hh : b.val = x := power_inj (congrArg Subtype.val h)
    exact hn (hh ▸ b.property)
  · rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _

omit [CharP R 17] in
theorem integral_p (hp : x^17 ∈ A) : IsIntegral A x := by
  apply IsIntegral.of_pow (by decide : 0 < 17)
  exact isIntegral_algebraMap (x:= (⟨x^17,hp⟩ : A))

theorem simple_p (hp : x^17 ∈ A) (hn : x ∉ A) : finrank A A⟮x⟯ = 17 := by
  rw [adjoin.finrank (integral_p hp),minpoly_p hp hn,natDegree_X_pow_sub_C]

theorem power_degree (hx : Transcendental k x) :
    extensionDegree k⟮x^17⟯ k⟮x⟯ = 17 := by
  have he : k⟮x⟯ = enlarge k⟮x^17⟯ x := by
    refine le_antisymm (adjoin_simple_le_iff.mpr (mem_enlarge _ x)) (enlarge_le ?_
      (mem_adjoin_simple_self _ _))
    exact adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self k x) 17)
  rw [he,enlarge,degree_restrict]
  exact simple_p (mem_adjoin_simple_self k _) (not_in_power hx)

omit [CharP R 17] in
theorem degree_to_top (A : IntermediateField k R) : extensionDegree A ⊤ = finrank A R := by
  have he : adjoin A ((⊤ : IntermediateField k R) : Set R) = ⊤ := by
    apply top_unique
    exact fun _ _ => subset_adjoin A _ (show _ ∈ (⊤ : IntermediateField k R) from trivial)
  rw [extensionDegree,he,IntermediateField.finrank_top']

theorem power_tower (hx : Transcendental k x) :
    finrank k⟮x^17⟯ R = 17 * finrank k⟮x⟯ R := by
  have hh : k⟮x^17⟯ ≤ k⟮x⟯ := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self k x) 17)
  rw [← degree_to_top,← degree_mul hh le_top,power_degree hx,degree_to_top]

end Septic.Frobenius
