import Septic.PricePlaneForm
import Septic.PricePlaneBasis

/-! Записка 58. §§3–4. Подстановка на скрученной прямой совместима с автоморфизмами. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
namespace Plane
variable {R : G →* Module.End k (Space k)} {a b : Space k →ₗ[k] P} {u : Space k →ₗ[k] M}
variable {r : ℕ} {c : k} {w : Space k →ₗ[k] M}

def value (r : ℕ) (c : k) (u : Space k →ₗ[k] M) :=
  form r (algebraMap k M c) (u (e k 0)) (u (e k 1)) (u (e k 2))

def Invariant (M : Type) [Field M] [Algebra k M] (R : G →* Module.End k (Space k))
    (r : ℕ) (c : k) : Prop :=
  ∀ (g : G) (u : Space k →ₗ[k] M), value r c (u.comp (R g)) = value r c u

def Twisted (ρ : G →* (P ≃ₐ[k] P)) (R : G →* Module.End k (Space k)) (j : P →ₐ[k] M)
    (E : IntermediateField k M) (u : Space k →ₗ[k] M) : Prop :=
  ∀ (σ : M ≃ₐ[E] M) (g : G), (∀ x, σ (j x) = j (ρ g x)) → ∀ v, σ (u v) = u (R g v)

theorem origin (j : P →ₐ[k] M) (E : IntermediateField k M)
    (ha : Compatible ρ R a) : Twisted ρ R j E (j.toLinearMap.comp a) := by
  intro σ g hg v
  change σ (j (a v)) = j (a (R g v))
  rw [hg,ha g v]

noncomputable def along (j : P →ₐ[k] M) (a b : Space k →ₗ[k] P) (t : M) :=
  j.toLinearMap.comp a + t • (j.toLinearMap.comp b)

theorem along_apply (t : M) (v : Space k) :
    along j a b t v = j (a v) + t * j (b v) := rfl

theorem along_twisted {t : M} (ha : Compatible ρ R a) (hb : Compatible ρ R b)
    (ht : t ∈ E) : Twisted ρ R j E (along j a b t) := by
  intro σ g hg v
  have he : σ t = t := σ.commutes (⟨t,ht⟩ : E)
  rw [along_apply,along_apply,map_add,map_mul,hg,hg,he,ha,hb]

theorem along_value [Finite G] (hu : Function.Injective ρ)
    (hf : Invariant M R r c) (ha : Compatible ρ R a) (hb : Compatible ρ R b)
    (σ : M ≃ₐ[base ρ j] M) (t : M) :
    σ (value r c (along j a b t)) = value r c (along j a b (σ t)) := by
  obtain ⟨π,hπ⟩ := ambient_permutation hu (le_refl (base ρ j))
  have he (v : Space k) : σ (along j a b t v) =
      (along j a b (σ t)).comp (R (π σ)) v := by
    rw [LinearMap.comp_apply,along_apply,along_apply,map_add,map_mul,hπ,hπ,ha,hb]
  have hc : σ (algebraMap k M c) = algebraMap k M c := (σ.restrictScalars k).commutes c
  rw [← hf (π σ) (along j a b (σ t))]
  simp only [value,form,map_add,map_mul,map_pow,he,hc]

theorem along_ne {t : M}
    (hd : a (e k 0) * b (e k 1) ≠ a (e k 1) * b (e k 0)) : along j a b t ≠ 0 := by
  intro hh
  have he (v : Space k) : j (a v) = -(t * j (b v)) := eq_neg_of_add_eq_zero_left
    (show along j a b t v = 0 by rw [hh];rfl)
  apply hd
  apply j.injective
  change j (a (e k 0) * b (e k 1)) = j (a (e k 1) * b (e k 0))
  rw [map_mul,map_mul,he,he]
  ring

end Plane

end Septic.Price
