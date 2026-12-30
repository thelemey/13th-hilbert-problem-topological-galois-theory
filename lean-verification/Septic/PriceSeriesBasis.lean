import Septic.PriceSmallSpan
import Septic.PriceMoveZero

/-! Записка 58. §5. Базис сечений и ограничение действия на линейную серию. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
open IntermediateField
open scoped IntermediateField
variable {b : D} {w : Point k D}
open MulAction Ninety Pic
open scoped Septic.Ninety
variable {G : Type} [Group G] {τ : G →* (D ≃ₐ[k] D)}

theorem independent_at_zero (ha : a ∈ divisorSpace k f) (h₀ : a ≠ 0) (h₁ : b ≠ 0)
    (hw : zeros f a w = 0) (hu : 0 < zeros f b w) (c : k) : a ≠ c • b := by
  intro he
  have hx : w.val a ≤ w.val b := by
    rw [he,Algebra.smul_def,map_mul]
    exact mul_le_of_le_one_left₀ zero_le' (w.property.2 c)
  exact (not_lt_of_ge hx) ((smaller_iff h₁).mpr hu |>.trans_eq (value_at_nonzero ha h₀ hw).symm)

theorem series_basis {V : Submodule k D} (ha : a ∈ V) (hb : b ∈ V) (hn : b ≠ 0)
    (hl : ∀ c : k, a ≠ c • b) (hs : ∀ z ∈ V, ∃ c d : k, z = c • a + d • b) :
    Nonempty ((k × k) ≃ₗ[k] V) := by
  let A : V := ⟨a,ha⟩
  let B : V := ⟨b,hb⟩
  let L : (k × k) →ₗ[k] V := {
    toFun := fun p => p.1 • A + p.2 • B
    map_add' := by
      intro p q
      change (p.1+q.1) • A + (p.2+q.2) • B = _
      rw [add_smul,add_smul];abel
    map_smul' := by
      intro c p
      change (c*p.1) • A + (c*p.2) • B = c • (p.1 • A + p.2 • B)
      rw [smul_add,mul_smul,mul_smul] }
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨c,d⟩ hh
    have he : c • a + d • b = 0 := congrArg Subtype.val hh
    by_cases hc : c = 0
    · rw [hc,zero_smul,zero_add] at he
      have hd := (smul_eq_zero.mp he).resolve_right hn
      rw [hc,hd];rfl
    have ht : c • a = (-d) • b := by rw [neg_smul];exact eq_neg_of_add_eq_zero_left he
    exact (hl (c⁻¹ * -d) (by rw [mul_smul,← ht,inv_smul_smul₀ hc])).elim
  intro z
  obtain ⟨c,d,hc⟩ := hs z.val z.property
  exact ⟨(c,d),Subtype.ext hc.symm⟩

noncomputable def seriesAction (hf : Preserved τ f) : G →* Module.End k (divisorSpace k f) where
  toFun g := (τ g).toLinearMap.restrict (fun _ hx => hf.stable g hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change τ 1 x.val = x.val
    rw [map_one];rfl
  map_mul' g j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change τ (g*j) x.val = τ g (τ j x.val)
    rw [map_mul,AlgEquiv.mul_apply]

end Septic.Price
