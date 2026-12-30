import Septic.NinetyRecoverMultiple
import Septic.NinetyPrimitive

/-! Записка 52. §8. Степень 90 и свойство делимости одновременно сохраняются при регулярной смене базы. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k B E M Ω : Type} [Field k] [Field B] [Field E] [Field M] [Field Ω]
    [Algebra B E] [Algebra E Ω] [Algebra B Ω] [IsScalarTower B E Ω]
    [Algebra B M] [Algebra E M]
    [Algebra M Ω] [IsScalarTower E M Ω] [IsScalarTower B M Ω]
    [Algebra k B] [Algebra k M] [IsScalarTower k B M]
    [Algebra k E] [Algebra k Ω] [IsScalarTower k E Ω] [IsScalarTower k B Ω]
    {D : IntermediateField B M} (π : A7 ≃* (M ≃ₐ[E] M))
variable {K : IntermediateField k Ω}

def DivisiblePrimitive (B : Type) [Field B] [Algebra B Ω] (K : IntermediateField k Ω)
    (π : A7 ≃* (M ≃ₐ[E] M)) (l : k) : Prop :=
  ∃ (z : Ω) (w : Label → Ω) (s : labelField k w),
    Multiple K w ∧ IsAlgebraic B z ∧ finrank E E⟮z⟯ = 90 ∧ Model l s (labelIn k w) ∧
    (∀ i, w i ∈ adjoin E (insert z (Set.range (algebraMap M Ω)))) ∧
    ∀ g, ∃ σ : Ω ≃ₐ[E] Ω, σ z = z ∧
      (∀ a, σ (algebraMap M Ω a) = algebraMap M Ω (π g a)) ∧ ∀ i, σ (w i) = w (g • i)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 130000 in
theorem divisible_primitive [IsAlgClosed k] [CharZero Ω] [Algebra.IsAlgebraic K Ω]
    [IsScalarTower k M Ω] [Normal B D] [CharZero B] [IsAlgClosed Ω]
    (hc : algebraicClosure B E = ⊥) (gen : adjoin E (D : Set M) = ⊤)
    [FiniteDimensional B D] {α : A7 ≃* (D ≃ₐ[B] D)}
    (he : ∀ g (a : D), (α g a : M) = π g a)
    (hD : algebraicClosure D M = ⊥)
    (hK : ∀ a ∈ K, ∃ m : M, algebraMap M Ω m = a) {q : B} (hsep : Separates K q)
    {l : k} (h : WithRecovery K q l α) : DivisiblePrimitive B K π l := by
  obtain ⟨N,_,_,_,_,_,_,_,_,j,R,θ,w,s,hd,hnd,_,hg,hθ,hw,m,hwg,hrc,_⟩ := h
  letI : FiniteDimensional B N := FiniteDimensional.trans B D N
  letI : FiniteDimensional B R := finite_of_finrank_pos (by rw [hd]; decide)
  let r := (j.restrictScalars B).comp R.val
  obtain ⟨z,hz⟩ := Field.exists_primitive_element B R
  obtain ⟨ha,hdeg,hr⟩ := regular_primitive hc r hz
  have act (g : A7) : ∃ σ : Ω ≃ₐ[E] Ω, σ (r z) = r z ∧
      (∀ a, σ (algebraMap M Ω a) = algebraMap M Ω (π g a)) ∧
      ∀ i, σ (j (w i)) = j (w (g • i)) := by
    have ee (a : D) : j (θ g (algebraMap D N a)) = algebraMap M Ω (π g a) := by
      rw [hθ,j.commutes,IsScalarTower.algebraMap_apply D M Ω]
      exact congrArg (algebraMap M Ω) (he g a)
    obtain ⟨σ,hσ,hτ⟩ := lift_regular hc gen j (π g) ((θ g).restrictScalars B) ee
    exact ⟨σ,(hτ _).trans (congrArg j ((θ g).commutes z)),hσ,
      fun i => (hτ _).trans (congrArg j (hw g i))⟩
  let v : N →ₐ[k] Ω := (j.restrictScalars B).restrictScalars k
  have hi : Function.Injective w := fun a b hh => m.inj (Subtype.ext hh)
  have hv (i : Label) : f (algebraMap k Ω l) ((v ∘ w) i) = v s.val := by
    rw [Function.comp_apply,← v.commutes]
    exact (map_f v.toRingHom _ _).symm.trans (congrArg v (congrArg Subtype.val (root m.eqn i)))
  have hs (g : A7) : ∃ ν : Ω ≃ₐ[k] Ω, ∀ i, ν ((v ∘ w) i) = (v ∘ w) (g • i) := by
    obtain ⟨σ,_,_,hσ⟩ := act g
    exact ⟨σ.restrictScalars k,hσ⟩
  obtain ⟨t,_,ht⟩ := model_inside m.parameter (v.injective.comp hi) hv hs
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap B D).injective
  have hdv := multiple_section hD hK hsep j hwg hrc hnd
  exact ⟨r z,v ∘ w,t,hdv,ha,hdeg.trans hd,ht,fun i => regular_inside j hg hr (w i),act⟩

end Septic.Ninety
