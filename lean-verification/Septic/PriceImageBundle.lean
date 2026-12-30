import Septic.PriceImageScale
import Septic.PriceLinearized

/-! Записка 58. §8. Линеаризованное расслоение на образе имеет степень пучка максимальных полюсов. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}

namespace ImageSeries

theorem invariant {a z : U} {σ : G →* (U ≃ₐ[k] U)}
    (ha : a ≠ 0) (ho : (1:U) ∈ W) (hz : z ∈ W)
    (hp : ∀ x ∈ W, ∀ w : Point k U, w.val x ≤ max 1 (w.val z))
    (hs : ∀ g, ∀ x ∈ W, ∃ y ∈ W, σ g (a*x) = a*y) :
    ∀ g, ∀ w : Point k U, shifted k z a (translate (σ g) w).val = shifted k z a w.val := by
  let d (w : Point k U) := w.val a * max 1 (w.val z)
  have he (w : Point k U) : d w = max (w.val (a*1)) (w.val (a*z)) := by
    rw [map_mul,map_one,map_mul]
    rcases le_total 1 (w.val z) with hl|hl
    · exact congrArg (w.val a * ·) (max_eq_right hl) |>.trans
        (max_eq_right (mul_le_mul_of_nonneg_left hl zero_le')).symm
    exact congrArg (w.val a * ·) (max_eq_left hl) |>.trans
      (max_eq_left (mul_le_mul_of_nonneg_left hl zero_le')).symm
  have hl (g : G) (w : Point k U) : d (translate (σ g) w) ≤ d w := by
    have hu (x) (hx : x ∈ W) : (translate (σ g) w).val (a*x) ≤ d w := by
      obtain ⟨y,hy,hy'⟩ := hs g x hx
      change w.val (σ g (a*x)) ≤ _
      rw [hy',map_mul]
      exact mul_le_mul_of_nonneg_left (hp y hy w) zero_le'
    rw [he (translate (σ g) w)]
    exact max_le (hu _ ho) (hu _ hz)
  intro g w
  apply WithZero.exp_injective
  rw [shifted_value ha,shifted_value ha]
  refine le_antisymm (hl g w) ?_
  have hi : translate (σ g⁻¹) (translate (σ g) w) = w := by
    apply Subtype.ext
    apply Valuation.ext
    intro x
    change w.val (σ g (σ g⁻¹ x)) = w.val x
    rw [← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl
  exact (congrArg d hi).symm.le.trans (hl g⁻¹ (translate (σ g) w))

theorem bundle [IsAlgClosed k] [CharZero D] [Finite G] {z : U}
    (h : ImageSeries V b U W) (hc : CurveField k U)
    (hs : ∀ g, ∀ x ∈ V, τ g x ∈ V) (hi : Function.Injective (restricted τ U (h.stable hs)))
    (hz : z ∈ W) (ht : Transcendental k z)
    (hp : ∀ x ∈ W, ∀ w : Point k U, w.val x ≤ max 1 (w.val z)) :
    Bundle (restricted τ U (h.stable hs)) (finrank k⟮z⟯ U) := by
  obtain ⟨a,ha,he⟩ := h.scale hs hi
  obtain ⟨S,hS,hT⟩ := hc.support {z,a}
  have hz' := hT z (by simp)
  have ha' := hT a (by simp)
  refine ⟨shifted k z a,S,shifted_support hS hz' ha',?_,
    invariant ha h.one hz hp he,a,ha,?_⟩
  · rw [shifted_degree hc hS ha',hc.degree hS hz' ht]
  intro w
  rw [shifted_at]
  omega

end ImageSeries

end Septic.Price
