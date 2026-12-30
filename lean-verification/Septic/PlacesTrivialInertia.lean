import Septic.PlacesRationalAction
import Septic.PlacesTelescoping
import Septic.TensorPair

/-! Записка 59. §5. Критерий тривиальной инерции по подполю коэффициентов и стабилизация при добавлении параметра. -/
namespace Septic.Places
open IntermediateField HasseWitt Torus
open scoped Classical IntermediateField
variable {M k Ω K : Type} [Field M] [Field k] [Field Ω] [Field K]
    [Algebra M Ω] [Algebra k Ω] {V : ValuationSubring Ω} {σ : Ω ≃+* Ω}

theorem stable_simple (hs : StableCoefficients M σ) {a : Ω} (ha : σ a = a) :
    StableCoefficients M⟮a⟯ σ := by
  rintro ⟨z,hz⟩
  suffices σ z ∈ M⟮a⟯ from ⟨⟨_,this⟩,rfl⟩
  induction hz using adjoin_induction with
  | mem z h =>
    rw [Set.mem_singleton_iff.mp h,ha]
    exact mem_adjoin_simple_self M a
  | algebraMap c =>
    obtain ⟨b,hb⟩ := hs c
    rw [← hb]
    exact M⟮a⟯.algebraMap_mem b
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | inv z _ hz => rw [map_inv₀]; exact inv_mem hz
  | mul z w _ _ hz hw => rw [map_mul]; exact mul_mem hz hw

def FixesResidue (V : ValuationSubring Ω) (σ : Ω ≃+* Ω) : Prop :=
  ∀ x b, Reduces V x b → Reduces V (σ x) b

theorem trivial_inertia (hg : adjoin k (Set.range (algebraMap M Ω)) = ⊤)
    (j : M →+* Resid V) (hj : ∀ c, Reduces V (algebraMap M Ω c) (j c))
    (hs : StableCoefficients M σ) (hk : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω c)
    (hr : FixesResidue V σ) (x : Ω) : σ x = x := by
  have he (m : M) : σ (algebraMap M Ω m) = algebraMap M Ω m := by
    obtain ⟨b,hb⟩ := hs m
    have hh := hr _ _ (hj m)
    rw [← hb] at hh
    exact hb.symm.trans (congrArg (algebraMap M Ω) (j.injective ((hj b).unique hh)))
  have hx : x ∈ adjoin k (Set.range (algebraMap M Ω)) := by rw [hg]; trivial
  exact tensor_eq_on_adjoin (F:=k) σ.toRingHom (RingHom.id _) hk
    (s:=Set.range (algebraMap M Ω)) (by rintro _ ⟨m,rfl⟩;exact he m) ⟨x,hx⟩

theorem full_decomposition [Algebra K Ω]
    (h : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x, V.valuation (σ x) = V.valuation x) :
    decomposition K V = ⊤ := by
  apply eq_top_iff.mpr
  intro σ _ x
  rw [← V.valuation_le_one_iff,← V.valuation_le_one_iff,h σ x]

end Septic.Places
