import Septic.CurveIndexSectionArray
import Septic.CurveIndexTurnCounts
import Septic.CurveIndexFixedOrder

/-! Записка 04. §6. Оценка по числу троек, сохраняемых с точностью до вращения. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
variable [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]

def lastTriple : Triple := ⟨![4,5,6],by
  exact fun i j h => (by decide : ∀ i j : Fin 3, (![4,5,6] : Fin 3 → Label) i =
    (![4,5,6] : Fin 3 → Label) j → i = j) i j h⟩

omit [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D] in
theorem turn_fix (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y) (hc : SectionArray τ f c)
    (t : inertia F w) (g : A7) (ht : Turns (π.symm t.val).val (g • lastTriple : Triple)) :
    t.val (τ g (c 4 5 6)) = τ g (c 4 5 6) := by
  let a := π.symm t.val
  have he (x : D) : t.val x = τ a x := by rw [← hπ,show π a = t.val from π.apply_symm_apply _]
  rw [hc.equivariant,he,hc.equivariant]
  let i := g.val 4
  let j := g.val 5
  let l := g.val 6
  change (a.val i = i ∧ a.val j = j ∧ a.val l = l) ∨
    (a.val i = j ∧ a.val j = l ∧ a.val l = i) ∨
    (a.val i = l ∧ a.val j = i ∧ a.val l = j) at ht
  change c (a.val i) (a.val j) (a.val l) = c i j l
  rcases ht with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> rw [h₁,h₂,h₃]
  · exact hc.toSignedArray.rotate _ _ _
  exact (hc.toSignedArray.rotate _ _ _).symm

theorem turn_cost {p r : ℕ} (h : CurveField k D)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f 84) (hc : SectionArray τ f c)
    (t : inertia F w) (hr : f w.val % (orderOf t:ℤ) = r)
    (ht : ∃ u : Fin p → Triple, Function.Injective u ∧ ∀ i, Turns (π.symm t.val).val (u i)) :
    2520 * (p*r) ≤ 210 * (Nat.card (inertia F w) * 84) := by
  obtain ⟨u,hu,ht⟩ := ht
  rw [← ordered_count]
  apply fixed_cost h π hπ hf hd hc.nonzero (hc.section_mem _ _ _) t hr
    lastTriple (moveTriple _) u hu
  intro i g hg
  exact turn_fix π hπ hc t g (by rw [hg];exact ht i)

end Septic.CurveIndex
