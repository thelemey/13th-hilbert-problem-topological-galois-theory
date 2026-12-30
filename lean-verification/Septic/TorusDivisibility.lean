import Septic.TorusGaloisCost
import Septic.TorusNormalBound

/-! Записка 57. §3. Делимость необходимой вспомогательной степени для мультиквадратичного расширения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [IsAlgClosed k] [CharZero k] [CharZero Ω] {u : List ℕ}
variable {E F : IntermediateField k Ω}

include hi hy

theorem normal_divisibility [FiniteDimensional (generated k x) Ω] [IsGalois (generated k x) Ω]
    (he : generated k x ≤ E) (hr : Route E F u) (hf : ∀ i, y i ∈ F) :
    2 ^ (n-u.sum) ∣ Descent.extensionDegree (generated k x) E := by
  let K := generated k x
  obtain ⟨V,I,π,hc,h₂,ha,hπ⟩ := full_inertia hi hy
  let σ := (overBase K).comp I.subtype
  refine galois_cost hc h₂ ha π (AlgHom.id k Ω) I.subtype (fun g a => rfl) he hr ?_
  intro τ g hg
  funext i
  have hh : σ g (τ (y i)) = τ (y i) := hg _ (hf i)
  have he' : (τ (y i)) ^ 2 = y i ^ 2 := by
    rw [← map_pow,hy]
    exact τ.commutes (inside k x i)
  obtain ⟨b,hb⟩ := signs_of_square he'
  rw [hb] at hh
  have hz : σ g (y i) = y i := by
    unfold signed at hh
    split at hh
    · exact hh
    rw [map_neg,neg_inj] at hh
    exact hh
  have hs : σ g (y i) = signed (π.p g i) (y i) := hπ g i
  exact signed_injective _ (radical_ne hi hy i) (show signed (π.p g i) (y i) = signed 0 (y i)
    by rw [← hs,hz];simp [signed])

theorem divisibility_identified {K : IntermediateField k Ω} (hK : K = generated k x)
    (hd : FiniteDimensional K Ω) (hg : IsGalois K Ω) (he : K ≤ E)
    (hr : Route E F u) (hf : ∀ i, y i ∈ F) :
    2 ^ (n-u.sum) ∣ Descent.extensionDegree K E := by
  subst K
  exact normal_divisibility hi hy he hr hf

end Septic.Torus
