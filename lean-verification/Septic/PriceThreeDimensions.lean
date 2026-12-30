import Septic.PriceNormalKernel
import Septic.PriceThreeGaps

/-! Записка 58. §§8–9. Сравнение границ рода ограничивает размерность всей полной системы. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}
open Equiv
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]

theorem s6_sections (e : G ≃* Perm (Fin 6)) (hc : CurveField k D)
    (hi : Function.Injective τ) (hd : Degree k f m) (hs : Preserved τ f)
    (hm : m < 24) : finrank k (divisorSpace k f) ≤ 4 := by
  by_contra! h
  obtain ⟨v,hv⟩ := hc.has_place
  letI := (jump_dimension hc hd (le_refl _) ⟨v,hv⟩).1
  have hn : NoSmallKernel G m := by
    apply no_small_symmetric e (by rw [Fintype.card_fin])
    rw [nat_card_alternatingGroup,Nat.card_fin]
    exact hm.trans_le (by decide)
  obtain ⟨U,σ,d,hu,hσ,hb,hp,hl,_,_,hg⟩ := image_comparison hc hd (le_refl _) hi
    (fun g _ hx => hs.stable g hx) hn (r:=4) (by decide) h
  exact (s6_genus e hu hσ hb hp (hl.trans_lt hm) (le_refl 4)).not_ge hg

theorem a7_sections (e : G ≃* A7) (hc : CurveField k D)
    (hi : Function.Injective τ) (hd : Degree k f m) (hs : Preserved τ f)
    (hm : m < 60) : finrank k (divisorSpace k f) ≤ 9 := by
  by_contra! h
  obtain ⟨v,hv⟩ := hc.has_place
  letI := (jump_dimension hc hd (le_refl _) ⟨v,hv⟩).1
  have hn : NoSmallKernel G m := by
    letI : IsSimpleGroup A7 := simple_six_up (by rw [Fintype.card_fin];decide)
    apply no_small_simple e
    rw [A7,nat_card_alternatingGroup,Nat.card_fin]
    exact hm.trans_le (by decide)
  obtain ⟨U,σ,d,hu,hσ,hb,hp,hl,_,_,hg⟩ := image_comparison hc hd (le_refl _) hi
    (fun g _ hx => hs.stable g hx) hn (r:=9) (by decide) h
  exact (a7_genus e hu hσ hb hp (hl.trans_lt hm) (le_refl 9)).not_ge hg

theorem s7_sections (e : G ≃* Perm Label) (hc : CurveField k D)
    (hi : Function.Injective τ) (hd : Degree k f m) (hs : Preserved τ f)
    (hm : m < 120) : finrank k (divisorSpace k f) ≤ 13 := by
  by_contra! h
  obtain ⟨v,hv⟩ := hc.has_place
  letI := (jump_dimension hc hd (le_refl _) ⟨v,hv⟩).1
  have hn : NoSmallKernel G m := by
    apply no_small_symmetric e (by rw [Fintype.card_fin];decide)
    rw [nat_card_alternatingGroup,Nat.card_fin]
    exact hm.trans_le (by decide)
  obtain ⟨U,σ,d,hu,hσ,hb,hp,hl,_,_,hg⟩ := image_comparison hc hd (le_refl _) hi
    (fun g _ hx => hs.stable g hx) hn (r:=13) (by decide) h
  exact (s7_genus e hu hσ hb hp (hl.trans_lt hm) (le_refl 13)).not_ge hg

end Septic.Price
