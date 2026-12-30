import Septic.PriceSeriesBasis
import Septic.PriceBundleHurwitz
import Septic.PriceClifford

/-! Записка 58. §7. Большая подгруппа обязана нетривиально действовать на сечениях. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}
open Equiv

omit [Finite G] in
theorem Bundle.representation {J : Type} [Group J] [Finite J] (ι : J →* G)
    (hj : Function.Injective ι) (h : CurveField k M) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hp : 0 < m) (hl : 12*m < Nat.card J)
    (hg : m ≤ gapGenus k M) (hb : Bundle τ m) :
    ∃ V : Submodule k M, FiniteDimensional k V ∧ 2 * finrank k V ≤ m+2 ∧
      ∃ r : G →* Module.End k V, r.comp ι ≠ 1 := by
  obtain ⟨f,T,hT,he,hf,b,hn,hb⟩ := hb
  have hd : Degree k f m := ⟨T,hT,he⟩
  have hs : Preserved τ f := hf
  have hs' : Preserved (τ.comp ι) f := fun g w => hs (ι g) w
  have ht (x : J) : orderOf x ≤ 12 := by rw [← orderOf_injective ι hj];exact ho _
  have hx := (mem_series hn).mpr hb
  obtain ⟨g,w,hw,hv⟩ := hs'.pair h hd (hi.comp hj) ht hl hp hx hn
  have hfin := (jump_dimension h hd (le_refl (divisorSpace k f)) w).1
  refine ⟨divisorSpace k f,hfin,clifford_small h hd hg,seriesAction hs,?_⟩
  intro hh
  have hu : (τ.comp ι) g b = b :=
    congrArg Subtype.val (DFunLike.congr_fun (DFunLike.congr_fun hh g) (⟨b,hx⟩ : divisorSpace k f))
  rw [hu] at hw
  omega

end Septic.Price
