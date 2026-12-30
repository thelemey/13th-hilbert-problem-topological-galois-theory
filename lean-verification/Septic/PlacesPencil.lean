import Septic.PlacesIntercept
import Septic.PlacesParametric
import Septic.PlacesTrivialInertia

/-! Записка 59. §5. Построение нормирования с униформизатором b − (f + ag) по полевой теореме Бертини. -/
namespace Septic.Places
open IntermediateField HasseWitt Torus
open scoped Classical IntermediateField
variable {F B k Ω : Type} [Field F] [Field B] [Field k] [Field Ω]
    [Algebra F B] [Algebra B Ω] [Algebra F Ω] [IsScalarTower F B Ω]
    [Algebra F k] [Algebra k Ω] [IsScalarTower F k Ω] {u : Fin 2 → k}

set_option maxHeartbeats 1000000 in
theorem pencil [IsAlgClosed F] [CharZero Ω]
    (hu : IsTranscendenceBasis F u) (hb : AlgebraicIndependent B (algebraMap k Ω ∘ u))
    {f g : B} (hi : AlgebraicIndependent F ![f,g])
    (hg : adjoin k (Set.range (algebraMap B Ω)) = ⊤) :
    let a := algebraMap k Ω (u 1)
    let M := B⟮a⟯
    let t := algebraMap k Ω (u 0) - (algebraMap B Ω f + a * algebraMap B Ω g)
    ∃ (V : ValuationSubring Ω) (j : M →+* Resid V),
      (∀ c, Reduces V (algebraMap M Ω c) (j c)) ∧ t ≠ 0 ∧ Reduces V t 0 ∧
      ConstantUnits k V ∧ CyclicOn V t Set.univ ∧
      ∀ σ : Ω ≃+* Ω, StableCoefficients B σ → σ t = t →
        (∀ c, σ (algebraMap k Ω c) = algebraMap k Ω c) →
          (∀ x, V.valuation (σ x) = V.valuation x) ∧ (FixesResidue V σ → ∀ x, σ x = x) := by
  intro a M t
  let z : M := ⟨a,mem_adjoin_simple_self B a⟩
  have he : u = ![u 0,u 1] := by funext i; fin_cases i <;> rfl
  have ht : AlgebraicIndependent B ![algebraMap k Ω (u 0),a] := by
    rw [show ![algebraMap k Ω (u 0),a] = algebraMap k Ω ∘ u by funext i;fin_cases i <;> rfl]
    exact hb
  obtain ⟨ha,hb'⟩ := independent_pair_iff.mp ht
  have hz : Transcendental B z := fun h => ha (h.algHom M.val)
  have hc := bertini_pencil hi hz (simple_generates B a)
  have hj := intercept_independent hi hz
  have hv : IsTranscendenceBasis F ![u 0,u 1] := by rw [← he]; exact hu
  letI : Algebra.IsAlgebraic F⟮u 1,u 0⟯ k := by
    rw [← pair_field]
    exact hv.isAlgebraic_field
  letI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hM : adjoin k (Set.range (algebraMap M Ω)) = ⊤ := by
    apply top_le_iff.mp
    rw [← hg]
    apply adjoin.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨algebraMap B M x,rfl⟩
  obtain ⟨V,j,hr,hn,h0,hk,hv',hs⟩ := parametric (M:=M) (Ω:=Ω) hj hv.1 hc rfl hb' hM
  have hte : algebraMap k Ω (u 0) - algebraMap M Ω (intercept z f g) = t := by
    rw [intercept,map_add,map_mul]
    rfl
  rw [hte] at hn h0 hv' hs
  refine ⟨V,j,hr,hn,h0,hk,hv',fun σ hd hf hfix => ?_⟩
  exact ⟨hs σ (stable_simple hd (hfix (u 1))) hf hfix,
    fun h => trivial_inertia hg (j.comp (algebraMap B M)) (fun c => hr (algebraMap B M c))
      hd hfix h⟩

end Septic.Places
