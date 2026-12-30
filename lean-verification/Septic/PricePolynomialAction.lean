import Septic.PriceSubstitute

/-! Записка 58. §2. Закон композиции следует из независимости исходных координат. -/
namespace Septic.Price
open MvPolynomial IntermediateField Module
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {U : IntermediateField k M}
    {n : ℕ} {x : Fin n → M}
variable {G : Type} [Group G] {σ : G →* (M ≃ₐ[k] M)} {τ : G →* (U ≃ₐ[k] U)}
    {L : G → Fin n → MvPolynomial (Fin n) k}

variable (h : Coordinates σ x L)

include h in
theorem Coordinates.substitution (hi : AlgebraicIndependent k x) (g r : G) (i : Fin n) :
    aeval (L g) (L r i) = L (g*r) i := by
  apply algebraicIndependent_iff_injective_aeval.mp hi
  have he : (aeval x).comp (aeval (L g)) = (σ g).toAlgHom.comp (aeval x) := by
    ext a
    simp only [AlgHom.comp_apply,aeval_X,AlgEquiv.coe_algHom,h g]
  rw [← AlgHom.comp_apply,he,AlgHom.comp_apply,h r,h (g*r),map_mul,AlgEquiv.mul_apply]
  rfl

include h in
theorem act_one (hi : AlgebraicIndependent k x) (p : MvPolynomial (Fin n) U) :
    act τ L 1 p = p := by
  have he : act τ L 1 = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [act_const,map_one];rfl
    intro i
    have hh : L 1 i = X i := algebraicIndependent_iff_injective_aeval.mp hi (by
      rw [h 1 i,map_one,aeval_X];rfl)
    rw [act_var,hh,map_X];rfl
  rw [he];rfl

include h in
theorem act_mul (hi : AlgebraicIndependent k x) (g r : G) (p : MvPolynomial (Fin n) U) :
    act τ L g (act τ L r p) = act τ L (g*r) p := by
  have he : (act τ L g).comp (act τ L r) = act τ L (g*r) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,act_const,act_const,act_const,map_mul,AlgEquiv.mul_apply]
    intro i
    rw [RingHom.comp_apply,act_var,act_base,h.substitution hi,act_var]
  exact DFunLike.congr_fun he p

include h in
theorem act_eval (ht : Over σ τ) (g : G) (p : MvPolynomial (Fin n) U) :
    aeval x (act τ L g p) = σ g (aeval x p) := by
  let f := (aeval x : MvPolynomial (Fin n) U →ₐ[U] M).toRingHom
  have he : f.comp (act τ L g) = (σ g).toAlgHom.toRingHom.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change aeval x (act τ L g (C a)) = σ g (aeval x (C a))
      rw [act_const,aeval_C,aeval_C]
      exact ht g a
    intro i
    change aeval x (act τ L g (X i)) = σ g (aeval x (X i : MvPolynomial (Fin n) U))
    rw [act_var,aeval_map_algebraMap,aeval_X,h g]
  exact DFunLike.congr_fun he p

end Septic.Price
