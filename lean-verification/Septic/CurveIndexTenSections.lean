import Septic.CurveIndexSixLine

/-! Записка 04. §§4–5. До степени 90 всякое ненулевое устойчивое пространство сечений имеет размерность не меньше десяти. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}

open Equiv Equiv.Perm

theorem seven_orders (g : A7) : orderOf g ≤ 7 := by
  have hh := List.mem_toFinset.mpr (cycle_orders (a:=true) g.val
    (fun _ => mem_alternatingGroup.mp g.property))
  rw [order_lists.2.2.2.1,Subgroup.orderOf_coe] at hh
  simp only [mem_insert,mem_singleton] at hh
  omega

theorem six_orders (g : alternatingGroup (Fin 6)) : orderOf g ≤ 5 := by
  have hh := List.mem_toFinset.mpr (cycle_orders (a:=true) g.val
    (fun _ => mem_alternatingGroup.mp g.property))
  rw [order_lists.2.1,Subgroup.orderOf_coe] at hh
  simp only [mem_insert,mem_singleton] at hh
  omega

variable [IsAlgClosed k] [CharZero k] [CharZero D]

theorem ten_sections [Finite G] (e : G ≃* A7) (h : CurveField k D)
    (hi : Function.Injective τ) (hp : 0 < m) (hm : m < 90)
    (hd : Degree k f m) (hf : Preserved τ f)
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : G →* Module.End k V) (j : V →ₗ[k] divisorSpace k f)
    (hj : Function.Injective j) (he : ∀ g v, j (ρ g v) = seriesAction hf g (j v)) :
    10 ≤ finrank k V := by
  by_contra! hh
  obtain ⟨ι,v,hι,hn,hv⟩ := JM.alternating_line (ρ.comp e.symm.toMonoidHom) hh
  have hG : Nat.card G = 2520 := by
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
    decide
  have hJ : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup,Nat.card_fin];decide
  have ho (g : G) : orderOf g ≤ 7 := (e.orderOf_eq g) ▸ seven_orders (e g)
  apply signed_line (e.symm.toMonoidHom.comp ι) (e.symm.injective.comp hι)
    hG hJ ho six_orders h hi hp hm hd hf ((map_ne_zero_iff j hj).mpr hn)
  intro g
  change seriesAction hf (e.symm (ι g)) (j v) = _ ∨ seriesAction hf (e.symm (ι g)) (j v) = _
  rw [← he]
  rcases hv g with h'|h'
  · exact Or.inl (congrArg j h')
  exact Or.inr ((congrArg j h').trans (map_neg j v))

end Septic.CurveIndex
