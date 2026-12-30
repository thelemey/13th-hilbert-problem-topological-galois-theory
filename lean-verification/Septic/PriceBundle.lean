import Septic.PriceCurveSections
import Septic.DegreeZero

/-! Записка 58. §2. Линеаризованное расслоение, заданное инвариантным дивизором, и его тензорные степени. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}
    {r : ℕ} {a : D}

def translate (g : D ≃ₐ[k] D) (w : Point k D) : Point k D :=
  ⟨w.val.comap g.toAlgHom.toRingHom,w.property.1.comp g.surjective,fun a => by
    change w.val (g (algebraMap k D a)) ≤ 1
    rw [g.commutes]
    exact w.property.2 a⟩

/-- Дивизор произвольного знака. Не требуется, чтобы сечение было инвариантно. -/
def Bundle (τ : G →* (D ≃ₐ[k] D)) (r : ℕ) : Prop :=
  ∃ (f : Valuation D ℤᵐ⁰ → ℤ) (S : Finset (Valuation D ℤᵐ⁰)), Pic.Support k f S ∧
    (∑ w ∈ S, f w) = r ∧
    (∀ g (w : Point k D), f (translate (τ g) w).val = f w.val) ∧
    ∃ a : D, a ≠ 0 ∧ ∀ w : Point k D, 0 ≤ placeOrder w.val a + f w.val

theorem Bundle.multiple (h : Bundle τ r) (s : ℕ) : Bundle τ (r*s) := by
  obtain ⟨f,T,ht,he,hi,b,hb,hs⟩ := h
  refine ⟨fun v => (s:ℤ)*f v,T,⟨ht.valid,fun w hw =>
    ht.cover w (right_ne_zero_of_mul hw)⟩,?_,fun g w => congrArg ((s:ℤ)*·) (hi g w),b^s,pow_ne_zero _ hb,?_⟩
  · rw [← mul_sum,he,Nat.cast_mul,mul_comm]
  intro w
  have hh : placeOrder w.val (b^s) = s * placeOrder w.val b := by
    simpa only [zpow_natCast] using order_zpow w.val b (s:ℤ)
  rw [hh,← mul_add]
  exact mul_nonneg (Int.natCast_nonneg _) (hs w)

noncomputable def shifted (k : Type) [Field k] [Algebra k D] (z a : D)
    (w : Valuation D ℤᵐ⁰) : ℤ :=
  if CurvePlace k w then (poleOrder w z : ℤ) - placeOrder w a else 0

theorem shifted_at (w : Point k D) (z a : D) :
    shifted k z a w.val = (poleOrder w.val z : ℤ) - placeOrder w.val a :=
  if_pos w.property

theorem shifted_support (hs : ∀ w ∈ S, CurvePlace k w) (hz : Supported k S z)
    (ha : Supported k S a) : Pic.Support k (shifted k z a) S := by
  refine ⟨hs,fun w hn => ?_⟩
  by_contra hm
  by_cases hw : CurvePlace k w
  · have h₀ := not_ne_iff.mp (fun h => hm (hz w hw h))
    have h₁ := not_ne_iff.mp (fun h => hm (ha w hw h))
    exact hn (by simp [shifted,hw,poleOrder,h₀,h₁])
  exact hn (if_neg hw)

theorem shifted_degree [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hs : ∀ w ∈ S, CurvePlace k w) (ha : Supported k S a) (z : D) :
    ∑ w ∈ S, shifted k z a w = (mapDegree S id z : ℤ) := by
  have he (w) (hw : w ∈ S) :
      shifted k z a w = (poleOrder w z : ℤ) - placeOrder w a := if_pos (hs w hw)
  rw [sum_congr rfl he,sum_sub_distrib,h.sum hs ha,sub_zero,← Nat.cast_sum]
  rfl

end Septic.Price
