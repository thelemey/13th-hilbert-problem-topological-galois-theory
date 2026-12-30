import Septic.PriceNoSymSix
import Septic.PriceCycleOrders

/-! Записка 58. §9. Ограничение на степень по инвариантной прямой подгруппы. -/
namespace Septic.Price
open Finset Module Equiv
open scoped Classical WithZero
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}

theorem six_orders (g : Perm (Fin 6)) : orderOf g ≤ 6 := by
  have hh := List.mem_toFinset.mpr (cycle_orders (a:=false) g (by simp))
  rw [order_lists.2.2.1] at hh
  simp only [mem_insert,mem_singleton] at hh
  omega

theorem Preserved.no_signed_line [IsAlgClosed k] [CharZero k] [CharZero D]
    {J : Type} [Group J] [Finite J] (ι : J →* G)
    (hj : Function.Injective ι) (h : CurveField k D) (hi : Function.Injective τ)
    (ho : ∀ g : J, orderOf g ≤ r) (hp : 0 < m) (hl : r*m < Nat.card J)
    (hd : Degree k f m) (hs : Preserved τ f)
    {v : divisorSpace k f} (hn : v ≠ 0)
    (hv : ∀ g, seriesAction hs (ι g) v = v ∨ seriesAction hs (ι g) v = -v) : False := by
  have hb : v.val ≠ 0 := fun he => hn (Subtype.ext he)
  have ht : Preserved (τ.comp ι) f := fun g w => hs (ι g) w
  obtain ⟨g,w,hw,hv'⟩ := ht.pair h hd (hi.comp hj) ho hl hp v.property hb
  have ha := (map_ne_zero_iff ((τ.comp ι) g) ((τ.comp ι) g).injective).mpr hb
  have hx := independent_at_zero (ht.stable g v.property) ha hb hw hv'
  rcases hv g with he|he
  · exact hx 1 (by rw [one_smul];exact congrArg Subtype.val he)
  exact hx (-1) (by rw [neg_one_smul];exact congrArg Subtype.val he)

theorem Bundle.system [IsAlgClosed k] [CharZero k] [CharZero D]
    (h : CurveField k D) (hb : Bundle τ m) :
    ∃ f, Degree k f m ∧ Preserved τ f ∧ Nontrivial (divisorSpace k f) ∧
      FiniteDimensional k (divisorSpace k f) := by
  obtain ⟨f,T,hT,he,hf,b,hn,hb⟩ := hb
  have hd : Degree k f m := ⟨T,hT,he⟩
  have hu : (⟨b,(mem_series hn).mpr hb⟩ : divisorSpace k f) ≠ 0 :=
    fun hh => hn (congrArg Subtype.val hh)
  obtain ⟨v,hv⟩ := h.has_place
  exact ⟨f,hd,hf,⟨⟨_,_,hu⟩⟩,(jump_dimension h hd (le_refl _) ⟨v,hv⟩).1⟩

end Septic.Price
