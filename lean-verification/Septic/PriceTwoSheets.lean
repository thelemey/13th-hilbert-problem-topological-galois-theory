import Septic.PriceRatioAction
import Septic.PricePencilOrder

/-! Записка 58. §§5, 7. Исключение малых степеней путём перехода к полю отношения сечений. -/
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

set_option maxHeartbeats 800000 in
theorem two_sheets [Finite G] [CharZero k] [CharZero D] [IsAlgClosed k]
    {σ : G →* Equiv.Perm Label} (hi : Function.Injective σ)
    (h : CurveField k D) (hu : Function.Injective τ)
    (hp : 0 < m) (hm : m ≤ 2) (hb : Bundle τ m) :
    Nat.card G ≤ 30*m := by
  by_contra! hl
  have ho := twelve hi
  have hg : m = 1 ∨ 0 < gapGenus k D := by
    by_contra! hx
    have := line_order h (by omega) hu ho (by omega)
    omega
  obtain ⟨f,T,hT,he,hf,b,hn,hb⟩ := hb
  have hd : Degree k f m := ⟨T,hT,he⟩
  have hs : Preserved τ f := hf
  have h₁ := (mem_series hn).mpr hb
  obtain ⟨g,w,hw,hv⟩ := hs.pair h hd hu ho (by omega) hp h₁ hn
  have h₀ := hs.stable g h₁
  have hne := (map_ne_zero_iff (τ g) (τ g).injective).mpr hn
  have hx := independent_at_zero h₀ hne hn hw hv
  have ht := transcendental_ratio hn hx
  have hz : ∀ z ∈ divisorSpace k f, ∃ c d : k, z = c • τ g b + d • b :=
    fun z hmem => small_span h hd hm hg h₀ h₁ hne hn hw hv hmem
  obtain ⟨e⟩ := series_basis h₀ h₁ hn hx hz
  letI : FiniteDimensional k (divisorSpace k f) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hd' : finrank k (divisorSpace k f) = 2 := by
    rw [← e.finrank_eq,Module.finrank_prod,Module.finrank_self]
  have hr := hs.ratio h₀ h₁ hn hz
  let ψ := restricted τ k⟮τ g b/b⟯ hr
  have hk : Nat.card ψ.ker ≤ m := ratio_kernel h hd hu h₀ h₁ ht hr
  obtain ⟨hc,hh⟩ := Descent.rational_genus_zero ht
  have hp' : Nat.card ψ.range ≤ 24 := pencil_order (τ:=ψ) hi hc hh (seriesAction hs) hd'
    (scalar_fixes hs h₀ h₁ hn hr) (hk.trans hm)
  have he' := ψ.ker.index_mul_card
  rw [Subgroup.index_ker] at he'
  have := Nat.mul_le_mul hp' hk
  omega

end Septic.Price
