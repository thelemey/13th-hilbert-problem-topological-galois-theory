import Septic.PriceImageDegree
import Septic.PriceImageBundle

/-! Записка 58. §8. Совместное получение верной верхней границы рода и линеаризованного расслоения на образе. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}

def NoSmallKernel (G : Type) [Group G] (m : ℕ) : Prop :=
  ∀ {T : Type} [Group T] (ρ : G →* T), Nat.card ρ.ker ≤ m → Function.Injective ρ

set_option maxHeartbeats 850000 in
theorem image_comparison [Finite G] [IsAlgClosed k] [CharZero D] [FiniteDimensional k V]
    (hc : CurveField k D) (hd : Degree k f m) (hv : V ≤ divisorSpace k f)
    (hi : Function.Injective τ) (hs : ∀ g, ∀ x ∈ V, τ g x ∈ V)
    (hn : NoSmallKernel G m) (hr : 2 ≤ r) (hw : r+1 ≤ finrank k V) :
    ∃ (U : IntermediateField k D) (σ : G →* (U ≃ₐ[k] U)) (d : ℕ),
      CurveField k U ∧ Function.Injective σ ∧ Bundle σ d ∧ 0 < d ∧ d ≤ m ∧
      0 < finrank U D ∧ d * finrank U D ≤ m ∧
      2 * gapGenus k U ≤ castelFormula d r := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < finrank k V by omega)
  obtain ⟨v,hv'⟩ := exists_ne (0:V)
  obtain ⟨U,W,h⟩ := image_series v.property (fun he => hv' (Subtype.ext he))
  have hu := h.curve hc (by omega)
  obtain ⟨e⟩ := h.linear
  letI : FiniteDimensional k W := e.symm.finiteDimensional
  obtain ⟨z,hz,ht,hp,hh⟩ := castel_system hu h.gen h.one hr (hw.trans_eq e.finrank_eq.symm)
  obtain ⟨hpos,hdeg⟩ := h.degree hc hd hv hz ht
  have h₁ : 0 < finrank k⟮z⟯ U := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
  have h₂ : 0 < finrank U D := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
  have hk := (Nat.le_of_dvd h₂ (h.kernel hi hs)).trans ((Nat.le_mul_of_pos_left _ h₁).trans hdeg)
  have hi' := hn _ hk
  exact ⟨U,_,_,hu,hi',h.bundle hu hs hi' hz ht hp,h₁,(Nat.le_mul_of_pos_right _ h₂).trans hdeg,
    h₂,hdeg,hh⟩

end Septic.Price
