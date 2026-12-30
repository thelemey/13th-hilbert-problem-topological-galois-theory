import Septic.PricePlanePoint
import Septic.PricePlaneFrame

/-! Записка 58. §§3–4. Оценка [G:H]·2r для простой подгруппы с инвариантной формой. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
namespace Plane
variable {R : G →* Module.End k (Space k)} {a b : Space k →ₗ[k] P} {u : Space k →ₗ[k] M}
variable {r : ℕ} {c : k} {w : Space k →ₗ[k] M}

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1250000

theorem curve_model [CharZero M] [IsAlgClosed M] [Finite G] [IsSimpleGroup G]
    (j : P →ₐ[k] M) (hu : Function.Injective ρ)
    (hr : 0 < r) (hc : (r+r).factorial < Nat.card G)
    (hf : Frame R) (hv : Invariant M R r c) :
    ∃ (E L : IntermediateField k M) (π : (M ≃ₐ[E] M) → G),
      base ρ j ≤ E ∧ 0 < extensionDegree (base ρ j) E ∧
      extensionDegree (base ρ j) E ≤ r+r ∧ Algebra.trdeg k L ≤ 1 ∧
      (∀ σ a, σ (j a) = j (ρ (π σ) a)) ∧ Distinguishes (modelOver L π).val := by
  obtain ⟨E,u,he,hp,hd,hn,hv',ht⟩ := point j hu hr hv
  obtain ⟨p,hp',he'⟩ := full_image hu he hp hd hc
  have ha (σ : M ≃ₐ[E] M) := ht σ _ (he' σ)
  obtain ⟨hx,hy⟩ := nonzero (E:=E) hf hn (by
    intro g
    obtain ⟨σ,rfl⟩ := hp' g
    exact ⟨σ,ha σ⟩)
  obtain ⟨L,hl,hL⟩ := all_ratios hr hv' hx
  let f (g : G) := u (R g (e k 1)) / u (R g (e k 0))
  have hm : f ∈ modelOver L (⇑p) := by
    refine ⟨fun _ => hL _ _,fun σ g => ?_⟩
    unfold f
    rw [map_div₀,ha σ,ha σ,map_mul,Module.End.mul_apply,Module.End.mul_apply]
  obtain ⟨g,hg⟩ := ratio_moves hf hx hy
  exact ⟨E,L,p,he,hp,hd,hl,he',simple_distinguishes hp' hm hg⟩

theorem upper [CharZero M] [IsAlgClosed M] [Finite G]
    {H : Type} [Group H] [Finite H] [IsSimpleGroup H]
    {ι : H →* G} {S : H →* Module.End k (Space k)}
    (j : P →ₐ[k] M) (hu : Function.Injective ρ) (hi : Function.Injective ι)
    (hr : 0 < r) (hc : (r+r).factorial < Nat.card H)
    (hf : Frame S) (hv : Invariant M S r c) :
    price ρ j 1 ≤ ι.range.index * (r+r) := by
  obtain ⟨E,L,p,he,hp,hd,hl,he',hm⟩ :=
    curve_model (ρ:=ρ.comp ι) j (hu.comp hi) hr hc hf hv
  exact induce_price hu hi he hp hd he' hm (by rw [Nat.cast_one];exact hl)

end Plane

end Septic.Price
