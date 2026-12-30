import Septic.PlacesCompatibility
import Septic.PlacesRegularPlace

/-! Записка 59. §5. Тривиальная инерция на поле коэффициентов и дискретность места общего сечения. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {F M k : Type} [Field F] [Field M] [Field k]
    [Algebra F M] [Algebra F k] {u h : M} {a b : k}
open Torus
variable {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower F k Ω] [IsScalarTower F M Ω] [CharZero M]
open HasseWitt

set_option maxHeartbeats 800000 in
theorem parametric [Algebra.IsAlgebraic F⟮a,b⟯ k]
    (hi : AlgebraicIndependent F ![h,u]) (hj : AlgebraicIndependent F ![b,a])
    (hc : algebraicClosure F⟮u,h⟯ M = ⊥)
    (ha : algebraMap k Ω a = algebraMap M Ω u)
    (hb : Transcendental M (algebraMap k Ω b))
    (hg : adjoin k (Set.range (algebraMap M Ω)) = ⊤) :
    let t := algebraMap k Ω b - algebraMap M Ω h
    ∃ (V : ValuationSubring Ω) (j : M →+* Resid V),
      (∀ a, Reduces V (algebraMap M Ω a) (j a)) ∧ t ≠ 0 ∧ Reduces V t 0 ∧
      ConstantUnits k V ∧ CyclicOn V t Set.univ ∧
      ∀ σ : Ω ≃+* Ω, StableCoefficients M σ → σ t = t →
        (∀ a, σ (algebraMap k Ω a) = algebraMap k Ω a) →
          ∀ x, V.valuation (σ x) = V.valuation x := by
  intro t
  have he : algebraMap k Ω b = t + algebraMap M Ω h := (sub_add_cancel _ _).symm
  have ht : Transcendental M t := by
    intro hh
    exact hb (he.symm ▸ hh.add (isAlgebraic_algebraMap h))
  have hn : t ≠ 0 := fun h0 => ht (h0.symm ▸ isAlgebraic_zero)
  obtain ⟨V,j,hr,hz⟩ := parameter_place ht
  obtain ⟨e,hl,hf⟩ := pair_map hi hj
  have hp := pair_compatibility e hl hf j hr ha he hz
  let C := F⟮u,h⟯
  let D := F⟮a,b⟯
  letI : Algebra C D := e.toRingHom.toAlgebra
  letI : Algebra C k := ((algebraMap D k).comp e.toRingHom).toAlgebra
  letI : IsScalarTower C D k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsAlgebraic C D := ⟨fun d => by
    obtain ⟨c,rfl⟩ := e.surjective d
    exact isAlgebraic_algebraMap (A:=D) (R:=C) c⟩
  letI := Algebra.IsAlgebraic.trans C D k
  let H := generated M ![t]
  have hs : adjoin H (Set.range (algebraMap k Ω)) = ⊤ := by
    let B := adjoin H (Set.range (algebraMap k Ω))
    apply eq_top_iff.mpr
    intro x hx0
    clear hx0
    have hx : x ∈ adjoin k (Set.range (algebraMap M Ω)) := by rw [hg]; trivial
    induction hx using adjoin_induction with
    | mem z hz =>
      obtain ⟨m,rfl⟩ := hz
      exact B.algebraMap_mem (⟨_,H.algebraMap_mem m⟩ : H)
    | algebraMap c => exact subset_adjoin H _ (Set.mem_range_self c)
    | add z w _ _ hz hw => exact B.add_mem hz hw
    | inv z _ hz => exact B.inv_mem hz
    | mul z w _ _ hz hw => exact B.mul_mem hz hw
  exact ⟨V,j,hr,hn,hz,regular_place (C:=C) (k:=k) j hr hc (fun c => (hp c).1)
    (fun c => (hp c).2) hs hn hz⟩

end Septic.Places
