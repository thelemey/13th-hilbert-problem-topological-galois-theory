import Septic.NinetyRestrictedAction
import Septic.NinetyConstantModel

/-! Записка 52. Малая модель точного действия с двумя независимыми параметрами для сечения. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical
variable {k P G : Type} [Field k] [Field P] [Algebra k P] [Group G]
    {τ : G →* (P ≃ₐ[k] P)}

theorem small_action [IsAlgClosed k] [Algebra ℚ k] [Finite G] [Nontrivial G]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hf : (⊤ : IntermediateField k P).FG) (hi : Function.Injective τ) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra F k)
      (_ : Algebra F P) (_ : IsScalarTower F k P) (u : Fin 2 → k)
      (B : IntermediateField F P) (σ : G →* (B ≃ₐ[F] B)) (q : B),
      IsTranscendenceBasis F u ∧ AlgebraicIndependent B (algebraMap k P ∘ u) ∧
      adjoin B (Set.range (algebraMap k P)) = ⊤ ∧ Function.Injective σ ∧
      (∀ g (a : B), (σ g a).val = τ g a) ∧ Transcendental F q ∧ ∀ g, σ g q = q := by
  letI : Algebra ℚ P := ((algebraMap k P).comp (algebraMap ℚ k)).toAlgebra
  letI : IsScalarTower ℚ k P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨q,hq,hg⟩ := fixed_parameter hi
  obtain ⟨S,hs,hqs,he,ha⟩ := stable_generators τ hf q
  obtain ⟨F,_,_,_,_,_,u,hu,hb⟩ := two_constants hk hs
  let B := adjoin F S
  obtain ⟨σ,hσ,hσ'⟩ := adjoin_restricted F ha he hi
  let v : B := ⟨q,subset_adjoin F S hqs⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,u,B,σ,v,hu,hb,
    generate_over_smaller B (subset_adjoin F S) he,hσ,hσ',?_,fun g => ?_⟩
  · intro hm
    exact hq ((hm.algHom B.val).tower_top k)
  · exact Subtype.ext ((hσ' g v).trans (hg g))

end Septic.Ninety
