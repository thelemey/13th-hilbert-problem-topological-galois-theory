import Septic.WildGalois

/-! Записка 56. §2. Спуск инвариантных мероморфных форм. Отражение точности по функториальности Картье. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L]
    (h : CurveField k K) (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable {ω : Ω[L⁄k]} {η : Ω[K⁄k]}
include h H

theorem meromorphic_descent (hf : ∀ g, Monodromy.action (deck k K L g) ω = ω) :
    ∃! y, Monodromy.push (inclusion k K L) y = ω := by
  obtain ⟨s,hs⟩ := has_coordinate h
  obtain ⟨δ,hδ⟩ := normalized_derivation H (separating_up hs)
  let c := δ.liftKaehlerDifferential ω
  have he : ω = c • D k L (inclusion k K L s) := normalized_evaluation H hδ ω
  have hc (g : L ≃ₐ[K] L) : g c = c := by
    have hg := hf g
    change Monodromy.push (deck k K L g).toAlgHom ω = ω at hg
    rw [he,Monodromy.push_pure,AlgEquiv.coe_algHom,deck_fixes] at hg
    have hh := congrArg δ.liftKaehlerDifferential hg
    rw [evaluate_pure δ hδ,evaluate_pure δ hδ] at hh
    exact hh
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hc
  have hl : Monodromy.push (inclusion k K L) (a • D k K s) = ω := by
    rw [Monodromy.push_pure,he,show inclusion k K L a = c from ha]
  exact ⟨_,hl,fun _ e => push_injective h H (e.trans hl.symm)⟩

theorem exact_reflect :
    Exact (Monodromy.push (inclusion k K L) η) ↔ Exact η := by
  rw [← Cartier.kernel H,← Cartier.kernel h,Cartier.push h H]
  exact map_eq_zero_iff _ (push_injective h H)

end Septic.Wild
