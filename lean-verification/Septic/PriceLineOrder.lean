import Septic.PriceActionSignature
import Septic.PriceSpherical

/-! Записка 58. §5. Порядок большой группы кривой рода нуль и запрет подгрупп индекса два. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}

theorem line_order (h : CurveField k M) (hg : gapGenus k M = 0)
    (hi : Function.Injective τ) (ho : ∀ g : G, orderOf g ≤ 12) (hb : 24 < Nat.card G) :
    Nat.card G = 60 := by
  obtain ⟨g₀,es,hr,he,_⟩ := action_signature h hi
  rw [hg] at hr
  refine (spherical hb ?_ hr).2
  intro i hmem
  obtain ⟨hu,g,rfl⟩ := he i hmem
  exact ⟨hu,ho g,orderOf_dvd_natCard g⟩

theorem line_no_half (h : CurveField k M) (hg : gapGenus k M = 0)
    (hi : Function.Injective τ) (ho : ∀ g : G, orderOf g ≤ 12)
    (hb : 24 < Nat.card G) (J : Subgroup G) : J.index ≠ 2 := by
  intro hj
  have hc := J.index_mul_card
  rw [hj,line_order h hg hi ho hb] at hc
  have he := line_order h hg (τ:=τ.comp J.subtype) (hi.comp J.subtype_injective)
    (fun g => by rw [← Subgroup.orderOf_coe];exact ho g.val) (by omega)
  omega

end Septic.Price
