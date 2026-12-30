import Septic.PriceThreeDimensions
import Septic.PriceThreeCases

/-! Записка 58. §8. Исключение S₆ по действию A₆ на полном пространстве сечений. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {U : IntermediateField k D} {V : Submodule k D} {W : Submodule k U}
    {a b : D} {τ : G →* (D ≃ₐ[k] D)} {f : Valuation D ℤᵐ⁰ → ℤ} {m r : ℕ}
open Equiv
variable [Finite G] [IsAlgClosed k] [CharZero k] [CharZero D]

omit [Finite G] in
theorem Preserved.nontrivial_on {J : Type} [Group J] [Finite J] (ι : J →* G)
    (hj : Function.Injective ι) (h : CurveField k D) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hp : 0 < m) (hl : 12*m < Nat.card J)
    (hd : Degree k f m) (hs : Preserved τ f) (hb : b ∈ divisorSpace k f) (hn : b ≠ 0) :
    (seriesAction hs).comp ι ≠ 1 := by
  have hs' : Preserved (τ.comp ι) f := fun g w => hs (ι g) w
  have ht (x : J) : orderOf x ≤ 12 := by rw [← orderOf_injective ι hj];exact ho _
  obtain ⟨g,w,hw,hv⟩ := hs'.pair h hd (hi.comp hj) ht hl hp hb hn
  intro hh
  have hu : (τ.comp ι) g b = b :=
    congrArg Subtype.val (DFunLike.congr_fun (DFunLike.congr_fun hh g) (⟨b,hb⟩ : divisorSpace k f))
  rw [hu] at hw
  omega

theorem no_sym_six (e : G ≃* Perm (Fin 6)) (h : CurveField k D) (hi : Function.Injective τ)
    (ho : ∀ g : G, orderOf g ≤ 12) (hp : 0 < m) (hl : m < 24) (hb : Bundle τ m) : False := by
  obtain ⟨f,T,hT,he,hf,b,hn,hb⟩ := hb
  have hd : Degree k f m := ⟨T,hT,he⟩
  have hs : Preserved τ f := hf
  let ι := e.symm.toMonoidHom.comp (alternatingGroup (Fin 6)).subtype
  have hj : Function.Injective ι := e.symm.injective.comp Subtype.val_injective
  have hc : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup,Nat.card_fin];decide
  have hu := hs.nontrivial_on ι hj h hi ho hp (by omega) hd ((mem_series hn).mpr hb) hn
  obtain ⟨v,hv⟩ := h.has_place
  letI := (jump_dimension h hd (le_refl _) ⟨v,hv⟩).1
  exact (show ¬ 5 ≤ 4 by decide) ((alt_six_dimension _ hu).trans (s6_sections e h hi hd hs hl))

end Septic.Price
