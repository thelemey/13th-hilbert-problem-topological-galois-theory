import Septic.NinetyLiftRegular
import Septic.NinetyRegularInside
import Septic.NinetyPrescribed

/-! Записка 52. После регулярной смены базы остаётся один образующий степени 90. Согласованное действие сохраняет его. -/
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

def Primitive (k B Ω : Type) [Field k] [Field B] [Field Ω]
    [Algebra k Ω] [Algebra B Ω] [Algebra E Ω] [Algebra M Ω]
    (π : A7 ≃* (M ≃ₐ[E] M)) (l : k) : Prop :=
  ∃ (z : Ω) (w : Label → Ω) (s : labelField k w),
    IsAlgebraic B z ∧ finrank E E⟮z⟯ = 90 ∧ Model l s (labelIn k w) ∧
    (∀ i, w i ∈ adjoin E (insert z (Set.range (algebraMap M Ω)))) ∧
    ∀ g, ∃ σ : Ω ≃ₐ[E] Ω, σ z = z ∧
      (∀ a, σ (algebraMap M Ω a) = algebraMap M Ω (π g a)) ∧ ∀ i, σ (w i) = w (g • i)

theorem primitive [IsAlgClosed k] [CharZero B] [IsAlgClosed Ω]
    (hc : algebraicClosure B E = ⊥) (gen : adjoin E (D : Set M) = ⊤)
    [FiniteDimensional B D] {α : A7 ≃* (D ≃ₐ[B] D)}
    (he : ∀ g (a : D), (α g a : M) = π g a)
    {l : k} (h : Prescribed Ω l α) : Primitive k B Ω π l := by
  obtain ⟨N,_,_,_,_,_,_,_,_,j,R,θ,w,s,hd,_,hg,hθ,hw,m,_⟩ := h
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
  exact ⟨r z,v ∘ w,t,ha,hdeg.trans hd,ht,fun i => regular_inside j hg hr (w i),act⟩

end Septic.Ninety
