import Septic.PriceImageSeries

/-! Записка 58. §8. Точное действие на поле образа позволяет линеаризовать серию переменным усреднением. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}

namespace ImageSeries

theorem weighted_average {U : Type} [Field U] [Algebra k U] [Fintype G] {σ : G →* (U ≃ₐ[k] U)}
    (hi : Function.Injective σ) {c : G → U} (hc : c 1 ≠ 0) :
    ∃ x : U, (∑ g, c g * σ g x) ≠ 0 := by
  by_contra! hn
  have hl : LinearIndependent U (fun g : G => (σ g : U → U)) :=
    (linearIndependent_monoidHom U U).comp
      (fun g => (σ g).toAlgHom.toRingHom.toMonoidHom)
      (fun _ _ he => hi (AlgEquiv.ext fun a => DFunLike.congr_fun he a))
  have he : ∑ g, c g • (σ g : U → U) = 0 := by
    funext a
    rw [Finset.sum_apply]
    exact hn a
  exact hc (Fintype.linearIndependent_iff.mp hl c he 1)

theorem scale [Finite G] (h : ImageSeries V b U W)
    (hs : ∀ g, ∀ x ∈ V, τ g x ∈ V) (hi : Function.Injective (restricted τ U (h.stable hs))) :
    ∃ a : U, a ≠ 0 ∧ ∀ g, ∀ x ∈ W, ∃ y ∈ W, restricted τ U (h.stable hs) g (a*x) = a*y := by
  letI := Fintype.ofFinite G
  let σ := restricted τ U (h.stable hs)
  let c (g : G) : U := ⟨_,h.ratio (hs g _ h.base)⟩
  have he (g) : (c g).val * b = τ g b := div_mul_cancel₀ _ h.ne
  have hc : c 1 ≠ 0 := by
    intro hh
    have hu := he 1
    rw [hh,map_one] at hu
    change (0:D)*b = b at hu
    rw [zero_mul] at hu
    exact h.ne hu.symm
  obtain ⟨x,hx⟩ := weighted_average hi hc
  let u := ∑ g, c g * σ g x
  have hu : u.val * b = ∑ g, τ g (x.val*b) := by
    change U.val (∑ g, c g * σ g x) * b = _
    rw [map_sum,sum_mul]
    apply sum_congr rfl
    intro g _
    change (c g).val * τ g x.val * b = _
    rw [mul_right_comm,he,map_mul,mul_comm]
  have hf (g : G) : τ g (u.val*b) = u.val*b := by
    rw [hu,map_sum]
    simp only [← AlgEquiv.mul_apply,← map_mul τ]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun j => τ j (x.val*b))
  refine ⟨u⁻¹,inv_ne_zero hx,?_⟩
  intro g z hz
  obtain ⟨y,hy,hy'⟩ := h.cover _ (hs g _ (h.mul _ hz))
  have hr (a : U) : (u⁻¹*a).val = (a.val*b)/(u.val*b) := by
    rw [mul_div_mul_right _ _ h.ne,div_eq_mul_inv,mul_comm];rfl
  refine ⟨y,hy,Subtype.ext ?_⟩
  change τ g (u⁻¹*z).val = (u⁻¹*y).val
  rw [hr,hr,map_div₀,hf,hy']

end ImageSeries

end Septic.Price
