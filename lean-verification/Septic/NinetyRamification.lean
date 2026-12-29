import Septic.NinetyLayers
import Septic.GenusCanonical

/-! Записка 52. Точное множество ветвления и вклад каждого места. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}
variable (B : Layers l s) (hd : d ≠ 0)

include m B hd

omit B in
theorem Model.term_at (hs : Value w s a) :
    ramificationTerm d s w.val = (if a = 0 then 4 else if a = branch l then 2 else 1) - 1 := by
  have hh := m.order_finite hs
  have hp : 0 < placeOrder w.val (algebraMap k M a - s) := by
    rw [hh];split_ifs <;> decide
  rw [m.properties.1.finite_term w.property hd (a:=a) (by unfold fiberMult; omega),
    fiberMult,Int.toNat_of_nonneg hp.le,hh]

theorem Model.term_two (hv : v ∈ B.two) : ramificationTerm d s v = 1 := by
  have hh := m.term_at hd (finite_value B.two_mem hv)
  rw [if_neg m.parameter.branch_ne,if_pos rfl] at hh
  exact hh

theorem Model.term_four (hv : v ∈ B.four) : ramificationTerm d s v = 3 := by
  have hh := m.term_at hd (finite_value B.four_mem hv)
  rw [if_pos rfl] at hh
  exact hh

theorem Model.term_seven (hv : v ∈ B.seven) : ramificationTerm d s v = 6 := by
  obtain ⟨hu,hn⟩ := (B.seven_mem v).mp hv
  rw [m.properties.1.pole_term hu hd hn,poleOrder,m.pole_order hu hn]
  norm_num

theorem Model.term_outside (hv : CurvePlace k v) (hn : v ∉ B.two ∪ B.four ∪ B.seven) :
    ramificationTerm d s v = 0 := by
  simp only [mem_union,not_or] at hn
  have ht : v s ≤ 1 := le_of_not_gt fun hh =>
    hn.2 ((B.seven_mem v).mpr ⟨hv,order_of_pole v hh⟩)
  obtain ⟨a,ha⟩ := value_exists (w:=⟨v,hv⟩) m.properties.1 ht
  have hh := m.term_at hd ha
  have hu : v (algebraMap k M a - s) < 1 := by
    rw [← neg_sub,v.map_neg]
    exact value_iff.mp ha
  have h₀ : a ≠ 0 := fun he => hn.1.2 ((B.four_mem v).mpr ⟨hv,he ▸ hu⟩)
  have h₁ : a ≠ branch l := fun he => hn.1.1 ((B.two_mem v).mpr ⟨hv,he ▸ hu⟩)
  rw [if_neg h₀,if_neg h₁,sub_self] at hh
  exact hh

end Septic.Ninety
