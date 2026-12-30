import Septic.CurveIndexInvolutionCost
import Septic.CurveIndexTenSections

/-! Записка 04. §6. Чётность коэффициента невозможна над ветвлением порядка два или четыре. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]

theorem odd_coefficient (h : CurveField k D) (hi : Function.Injective τ)
    (π : A7 ≃* (D ≃ₐ[F] D)) (hπ : ∀ g y, π g y = τ g y)
    (hp : 0 < m) (hm : m < 90) (hd : Degree k f m) (hf : Preserved τ f)
    [FiniteDimensional k (divisorSpace k f)]
    (hn : 10 ≤ finrank k (divisorSpace k f)) (hl : finrank k (divisorSpace k f) ≤ 13)
    (hw : Nat.card (inertia F w) = 2 ∨ Nat.card (inertia F w) = 4) :
    f w.val % 2 ≠ 0 := by
  letI : Nontrivial (divisorSpace k f) :=
    Module.nontrivial_of_finrank_pos (show 0 < finrank k (divisorSpace k f) by omega)
  intro he
  rcases many_swaps (seriesAction hf) hl with ⟨ι,v,hι,hv,hv'⟩|⟨u,v,hu,hv,hv'⟩
  · have hJ : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [nat_card_alternatingGroup,Nat.card_fin];decide
    exact signed_line ι hι order_A7 hJ seven_orders six_orders h hi hp hm hd hf hv hv'
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2
    (show 2 ∣ Nat.card (inertia F w) by omega)
  have hz : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hh := involution_cost h π hπ hf hd hz v.property u hu
    (fun p => ⟨(hv' p).1,congrArg Subtype.val (hv' p).2⟩) t ht he
  rcases hw with hw|hw <;> rw [hw] at hh <;> omega

end Septic.CurveIndex
