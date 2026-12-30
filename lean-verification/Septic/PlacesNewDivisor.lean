import Septic.PlacesPencil
import Septic.PlacesModelDimension
import Septic.PlacesOrbitSet
import Septic.PlacesDivisorial
import Septic.PlacesFiniteGeneration

/-! Записка 59. §5. Новый дивизор с полной группой разложения для любого конечного расширения трёхмерного поля. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower k K Ω]
open HasseWitt Cardinal

def UnramifiedFull (K : Type) [Field K] [Algebra K Ω] (V : ValuationSubring Ω) : Prop :=
  decomposition K V = ⊤ ∧ ∀ σ : Ω ≃ₐ[K] Ω, FixesResidue V σ.toRingEquiv → σ = 1

set_option maxHeartbeats 1500000 in
theorem new_divisor [CharZero k] [IsAlgClosed k] [Algebra ℚ k] [FiniteDimensional K Ω]
    (hk : ℵ₀ ≤ Algebra.trdeg ℚ k) (hg : (⊤ : IntermediateField k K).FG)
    (hd : Algebra.trdeg k K = 3) :
    ∃ V : ValuationSubring Ω, Divisorial k (restrictPlace K V) ∧ UnramifiedFull K V := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨y,hy⟩ := three_elements k K hd
  obtain ⟨S,hs,hsy,he,hst⟩ := orbit_set (finite_generation (Ω:=Ω) hg) y
  letI : Algebra ℚ Ω := ((algebraMap k Ω).comp (algebraMap ℚ k)).toAlgebra
  letI : IsScalarTower ℚ k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨F,_,_,_,_,_,u,hu,hb⟩ := Ninety.two_constants hk hs
  let B := adjoin F S
  let z (i : Fin 3) : B := ⟨algebraMap K Ω (y i),subset_adjoin F S (hsy i)⟩
  have hi : AlgebraicIndependent F z := by
    apply AlgebraicIndependent.of_comp B.val
    exact (hy.map' (IsScalarTower.toAlgHom k K Ω).injective).restrictScalars
      (algebraMap F k).injective
  have hB : adjoin k (Set.range (algebraMap B Ω)) = ⊤ := by
    apply top_le_iff.mp
    rw [← he]
    exact adjoin.mono k _ _ (fun x hx => ⟨⟨x,subset_adjoin F S hx⟩,rfl⟩)
  let a := algebraMap k Ω (u 1)
  let M := B⟮a⟯
  letI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : 4 ≤ Algebra.trdeg F M := dimension_four hi (hb.transcendental 1)
  have hf : Algebra.trdeg F k = 2 := by
    rw [← hu.cardinalMk_eq_trdeg,mk_fin];norm_num
  obtain ⟨V,j,hr,hn,hz,hk',hc,hσ⟩ := pencil hu hb (first_pair hi) hB
  let t := algebraMap k K (u 0) - (y 0 + algebraMap k K (u 1) * y 1)
  have ht : algebraMap k Ω (u 0) - (algebraMap B Ω (z 0) + a * algebraMap B Ω (z 1)) =
      algebraMap K Ω t := by
    unfold t
    rw [map_sub,map_add,map_mul,← IsScalarTower.algebraMap_apply k K Ω,
      ← IsScalarTower.algebraMap_apply k K Ω]
    rfl
  rw [ht] at hn hz hc hσ
  have hp (σ : Ω ≃ₐ[K] Ω) := hσ σ.toRingEquiv (model_stable (k:=k) (F:=F) (σ:=σ) (hst σ)) (σ.commutes t)
    (over_constants σ)
  exact ⟨V,divisorial hd hf hm j hr hk' hn hz hc,
    full_decomposition (fun σ => (hp σ).1),fun σ h => AlgEquiv.ext ((hp σ).2 h)⟩

end Septic.Places
