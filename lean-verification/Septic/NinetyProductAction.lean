import Septic.RegularTensor

/-! Записка 52. Продолжение двух автоморфизмов на поле функций независимого произведения. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M P T : Type} [Field k] [Field M] [Field P] [Field T]
    [Algebra k M] [Algebra k P] [Algebra k T] [Algebra P T] [IsScalarTower k P T]
    {i : M →ₐ[k] T}

theorem fraction_form (h : adjoin P (Set.range i) = ⊤) (x : T) :
    ∃ a b, x = tensorEval P i a / tensorEval P i b := by
  let f := tensorEval P i
  have hh : Algebra.adjoin P (Set.range i) ≤ f.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y,rfl⟩
    refine ⟨1 ⊗ₜ[k] y,?_⟩
    change algebraMap P T 1 * i y = i y
    rw [map_one,one_mul]
  have hx : x ∈ adjoin P (Set.range i) := by rw [h]; trivial
  obtain ⟨a,ha,b,hb,he⟩ := mem_adjoin_iff_div.mp hx
  obtain ⟨u,rfl⟩ := hh ha
  obtain ⟨v,rfl⟩ := hh hb
  exact ⟨u,v,he⟩

theorem product_action (hi : Function.Injective (tensorEval P i)) (h : adjoin P (Set.range i) = ⊤)
    (α : P ≃ₐ[k] P) (β : M ≃ₐ[k] M) :
    ∃ γ : T ≃ₐ[k] T, (∀ a, γ (algebraMap P T a) = algebraMap P T (α a)) ∧
      ∀ b, γ (i b) = i (β b) := by
  let R := P ⊗[k] M
  let f := tensorEval P i
  letI : Algebra R T := f.toRingHom.toAlgebra
  letI : IsDomain R := Function.Injective.isDomain f hi
  letI : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hi
  letI : IsFractionRing R T := by
    apply IsFractionRing.of_field
    exact fraction_form h
  let e := (Algebra.TensorProduct.congr α β).toRingEquiv
  let γ : T ≃+* T := IsFractionRing.ringEquivOfRingEquiv e
  have he (a : P) (b : M) : γ (algebraMap P T a * i b) = algebraMap P T (α a) * i (β b) := by
    change γ (algebraMap R T (a ⊗ₜ[k] b)) = algebraMap R T (e (a ⊗ₜ[k] b))
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e _
  have hp (a : P) : γ (algebraMap P T a) = algebraMap P T (α a) := by
    simpa only [map_one,mul_one] using he a 1
  have hc (a : k) : γ (algebraMap k T a) = algebraMap k T a := by
    rw [IsScalarTower.algebraMap_apply k P T,hp,α.commutes]
  refine ⟨AlgEquiv.ofRingEquiv hc,hp,fun b => ?_⟩
  simpa only [map_one,one_mul] using he 1 b

end Septic.Ninety
