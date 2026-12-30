import Septic.CurveIndexFiveInertia
import Septic.PriceNoSeven

/-! Записка 04. §4. Отсутствие прямой с действием через знак для любой вложенной A₆. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}

variable [IsAlgClosed k] [CharZero k] [CharZero D]

theorem signed_line [Finite G] {J : Type} [Group J] [Finite J] (ι : J →* G)
    (hj : Function.Injective ι) (hG : Nat.card G = 2520) (hJ : Nat.card J = 360)
    (ho : ∀ g : G, orderOf g ≤ 7) (h₅ : ∀ j : J, orderOf j ≤ 5)
    (h : CurveField k D) (hi : Function.Injective τ)
    (hp : 0 < m) (hm : m < 90) (hd : Degree k f m) (hf : Preserved τ f)
    {v : divisorSpace k f} (hn : v ≠ 0)
    (hv : ∀ g, seriesAction hf (ι g) v = v ∨ seriesAction hf (ι g) v = -v) : False := by
  letI : Fintype G := Fintype.ofFinite G
  let F := fixedField τ.range
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  letI : FiniteDimensional F D :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range D) D)
  let π : G ≃* (D ≃ₐ[F] D) :=
    (MonoidHom.ofInjective hi).trans (FixedPoints.toAlgAutMulEquiv τ.range D)
  have hc : Nat.card ι.range = 360 :=
    (Nat.card_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hJ
  have ht (g : G) (hg : g ∈ ι.range) : orderOf g ≤ 5 := by
    obtain ⟨j,rfl⟩ := hg
    rw [orderOf_injective ι hj]
    exact h₅ j
  have hb : v.val ≠ 0 := fun he => hn (Subtype.ext he)
  apply small_section π (fun _ _ => rfl) hG hc ho ht h hf hd hp hm hb v.property
  rintro _ ⟨j,rfl⟩
  rw [map_pow]
  rcases hv j with he|he
  · rw [show τ (ι j) v.val = v.val from congrArg Subtype.val he]
  rw [show τ (ι j) v.val = -v.val from congrArg Subtype.val he,neg_sq]

end Septic.CurveIndex
