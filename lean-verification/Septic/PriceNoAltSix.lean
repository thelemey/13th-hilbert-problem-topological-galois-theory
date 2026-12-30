import Septic.PriceTwoTriples
import Septic.PriceSixElements
import Septic.PriceNoPair

/-! Записка 58. §7. Точному представлению A₆ нужно не менее пяти измерений. -/
namespace Septic.Price
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G] [Finite G]
    [CharZero k] [CharZero M] [IsAlgClosed k] {τ : G →* (M ≃ₐ[k] M)} {m : ℕ}
open Equiv

theorem alt_six_dimension {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (r : alternatingGroup (Fin 6) →* Module.End k V) (hr : r ≠ 1) :
    5 ≤ finrank k V := by
  letI : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    simple_six_up (by rw [Fintype.card_fin])
  have hi := (MonoidHom.ker_eq_bot_iff r).mp
    (r.normal_ker.eq_bot_or_eq_top.resolve_right (mt MonoidHom.ker_eq_top_iff.mp hr))
  obtain ⟨ht,ht',hn,hc,h₁,h₂,h₃⟩ := SixElements.equations
  exact two_triples ht ht' hn hc h₁ h₂ h₃ SixElements.single SixElements.double hi

theorem no_alt_six (e : G ≃* alternatingGroup (Fin 6))
    (h : CurveField k M) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hb : Bundle τ 6) : False := by
  have hc : Nat.card G = 360 := by
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
    decide
  have hg := hb.hurwitz h hi ho (by decide) (by omega)
  have he : Nat.card (alternatingGroup (Fin 6)) = 360 := by rw [← Nat.card_congr e.toEquiv,hc]
  obtain ⟨V,hV,hd,r,hr⟩ := hb.representation e.symm.toMonoidHom e.symm.injective
    h hi ho (by decide) (by omega) (by omega)
  have := alt_six_dimension _ hr
  omega

end Septic.Price
