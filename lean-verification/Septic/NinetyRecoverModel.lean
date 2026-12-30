import Septic.NinetyRecoverOrbit

/-! Записка 52. §8. Малая модель действия с парой констант, независимой над композитом всех сопряжённых. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [Algebra P Ω] [IsScalarTower k P Ω] {K : IntermediateField k Ω}
variable {G : Type} [Group G] {τ : G →* (P ≃ₐ[k] P)}

theorem conjugate_model [IsAlgClosed k] [Algebra ℚ k] [Finite G] [Algebra.IsAlgebraic K Ω]
    {q : P} (hq : Transcendental k q) (hg : ∀ g, τ g q = q)
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hf : (⊤ : IntermediateField k P).FG) (hi : Function.Injective τ) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra F k)
      (_ : Algebra F P) (_ : IsScalarTower F k P)
      (_ : Algebra F Ω) (_ : IsScalarTower F k Ω) (u : Fin 2 → k)
      (B : IntermediateField F P) (σ : G →* (B ≃ₐ[F] B)) (v : B) (C : IntermediateField F Ω),
      IsTranscendenceBasis F u ∧ AlgebraicIndependent B (algebraMap k P ∘ u) ∧
      adjoin B (Set.range (algebraMap k P)) = ⊤ ∧ Function.Injective σ ∧
      (∀ g (a : B), (σ g a).val = τ g a) ∧ Transcendental F v ∧ (∀ g, σ g v = v) ∧
      v.val = q ∧ AlgebraicIndependent C (algebraMap k Ω ∘ u) ∧
      ∀ (η : Ω ≃ₐ[K] Ω) (a : B), η (algebraMap P Ω a.val) ∈ C := by
  letI : Algebra ℚ Ω := ((algebraMap k Ω).comp (algebraMap ℚ k)).toAlgebra
  letI : IsScalarTower ℚ k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨S,hs,hqs,he,ha⟩ := stable_generators τ hf q
  obtain ⟨V,hV,hv⟩ := finite_orbit_model (K:=K) hs
  obtain ⟨F,_,_,_,_,_,u,hu,hb⟩ := two_constants hk hV
  letI : Algebra F P := ((algebraMap k P).comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F k P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := adjoin F S
  obtain ⟨σ,hσ,hσ'⟩ := adjoin_restricted F ha he hi
  let v : B := ⟨q,subset_adjoin F S hqs⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,u,B,σ,v,adjoin F V,hu,?_,
    generate_over_smaller B (subset_adjoin F S) he,hσ,hσ',?_,fun g => ?_,rfl,hb,
    fun η => orbit_in_model η (hv η)⟩
  · exact independent_in_submodel hb (orbit_in_model 1 (hv 1))
  · intro hm
    exact hq ((hm.algHom B.val).tower_top k)
  · exact Subtype.ext ((hσ' g v).trans (hg g))

end Septic.Ninety
