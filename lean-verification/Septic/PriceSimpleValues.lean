import Septic.PriceFullImage

/-! Записка 58. §3. Для простой группы хватает одной непостоянной согласованной функции. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1200000

theorem simple_distinguishes [IsSimpleGroup G] (hp : Function.Surjective π)
    {u : G → M} (hu : u ∈ modelOver L π) {g : G} (hg : u g ≠ u 1) :
    Distinguishes (modelOver L π).val := by
  let φ := rightAction L π
  have he : φ.ker ≠ ⊤ := by
    intro ht
    have hh : φ g = 1 := MonoidHom.mem_ker.mp (ht.symm ▸ Subgroup.mem_top _)
    have hv := DFunLike.congr_fun hh (⟨u,hu⟩ : modelOver L π)
    have hw : u (1*g) = u 1 := congrFun (congrArg Subtype.val hv) 1
    exact hg (by rwa [one_mul] at hw)
  have hi := (MonoidHom.ker_eq_bot_iff φ).mp (φ.normal_ker.eq_bot_or_eq_top.resolve_right he)
  intro a b hab
  by_contra! h
  apply hab
  apply hi
  apply AlgEquiv.ext
  intro v
  apply Subtype.ext
  funext t
  change v.val (t*a) = v.val (t*b)
  obtain ⟨σ,rfl⟩ := hp t
  have hv := (mem_modelOver.mp v.property).2
  rw [← hv σ a,← hv σ b]
  exact congrArg σ (h v)

theorem one_function [Finite G] [IsSimpleGroup G] [CharZero M] [IsAlgClosed M]
    (hu : Function.Injective ρ) (he : base ρ j ≤ E)
    (hp : 0 < extensionDegree (base ρ j) E) (hd : extensionDegree (base ρ j) E ≤ d)
    (hc : d.factorial < Nat.card G) {u : G → M} {g : G} (hg : u g ≠ u 1)
    (hl : ∀ t, u t ∈ L)
    (ha : ∀ (σ : M ≃ₐ[E] M) (h : G), (∀ x, σ (j x) = j (ρ h x)) →
      ∀ t, σ (u t) = u (h*t)) :
    ∃ π : (M ≃ₐ[E] M) → G, (∀ σ a, σ (j a) = j (ρ (π σ) a)) ∧
      Distinguishes (modelOver L π).val := by
  obtain ⟨p,hp',he'⟩ := full_image hu he hp hd hc
  exact ⟨p,he',simple_distinguishes hp' (mem_modelOver.mpr ⟨hl,fun σ => ha σ _ (he' σ)⟩) hg⟩

end Septic.Price
