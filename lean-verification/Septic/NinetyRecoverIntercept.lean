import Septic.NinetySectionSymmetry
import Septic.NinetySectionField
import Septic.NinetyRegularBase

/-! Записка 52. §8. Общее сечение с явным равенством для значения функции в поле сечения. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {F B A P k : Type} [Field F] [Field B] [Field A] [Field P] [Field k]
    [Algebra F B] [Algebra F A] [Algebra B A] [IsScalarTower F B A]
    [Algebra B P] [Algebra F P] [IsScalarTower F B P]
    [Algebra F k] [Algebra k P] [IsScalarTower F k P] {u : Fin 2 → k}
variable {T : Type} [Field T] [Algebra B T] [Algebra F T] [IsScalarTower F B T]
    [Algebra A T] [IsScalarTower B A T] [IsScalarTower F A T] {r : A} {q : B}

omit [IsScalarTower F B T] in
theorem section_intercept [IsAlgClosed F] [CharZero A] [CharZero P]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k P ∘ u))
    (hP : adjoin B (Set.range (algebraMap k P)) = ⊤)
    (hr : Transcendental B r) (gen : B⟮r⟯ = ⊤) (hq : Transcendental F q)
    (hd : finrank A T = 90) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (i : T →ₐ[B] N),
      adjoin P (Set.range i) = ⊤ ∧ finrank P N = 90 ∧
      i (algebraMap A T r) + algebraMap P N (algebraMap k P (u 1)) *
        algebraMap P N (algebraMap B P q) = algebraMap P N (algebraMap k P (u 0)) ∧
      ∀ (τ : P ≃ₐ[k] P) (σ : B ≃ₐ[F] B) (γ : T ≃ₐ[F] T),
        (∀ a, τ (algebraMap B P a) = algebraMap B P (σ a)) →
        (∀ a, γ (algebraMap B T a) = algebraMap B T (σ a)) →
        γ (algebraMap A T r) = algebraMap A T r → σ q = q →
        ∃ ν : N ≃ₐ[k] N,
          (∀ a, ν (algebraMap P N a) = algebraMap P N (τ a)) ∧ ∀ x, ν (i x) = i (γ x) := by
  obtain ⟨_,_,_,hc,ht,he⟩ := regular_base hu hb hP hr gen hq
  letI : FiniteDimensional A T := finite_of_finrank_pos (by rw [hd]; decide)
  let Ω := AlgebraicClosure P
  let j : T →ₐ[A] Ω := IsAlgClosed.lift
  obtain ⟨N,i,hN,hg,hi,hd'⟩ := section_field hc j
  letI : IsScalarTower B A Ω := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B P Ω,IsScalarTower.algebraMap_apply B A P,
      IsScalarTower.algebraMap_apply A P Ω]
  letI : IsScalarTower B A N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B P N,IsScalarTower.algebraMap_apply B A P,
      IsScalarTower.algebraMap_apply A P N]
  refine ⟨N,i.restrictScalars B,hg,hd'.trans hd,?_,?_⟩
  · apply Subtype.ext
    change (i (algebraMap A T r)).val + algebraMap P Ω (algebraMap k P (u 1)) *
      algebraMap P Ω (algebraMap B P q) = algebraMap P Ω (algebraMap k P (u 0))
    unfold intercept at he
    rw [← IsScalarTower.algebraMap_apply B A P] at he
    rw [hi,j.commutes,IsScalarTower.algebraMap_apply A P Ω,← map_mul,← map_add,he]
  intro τ σ γ hτ hγ hγr hσ
  have hγq : γ (algebraMap A T (algebraMap B A q)) = algebraMap A T (algebraMap B A q) := by
    rw [← IsScalarTower.algebraMap_apply B A T,hγ,hσ]
  have hB (a : B) : j (algebraMap B T a) = algebraMap P Ω (algebraMap B P a) := by
    rw [IsScalarTower.algebraMap_apply B A T,j.commutes,
      ← IsScalarTower.algebraMap_apply B A Ω,← IsScalarTower.algebraMap_apply B P Ω]
  obtain ⟨ν,hν,hj⟩ := section_symmetry hu (independent_slope hr hq) ht he hP j N hN τ γ
    hγr hγq (fun a => by rw [hγ,hτ,hB]) hB
  exact ⟨ν,hν,fun x => Subtype.ext ((hj x (i x) (hi x)).trans (hi (γ x)).symm)⟩

end Septic.Ninety
