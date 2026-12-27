import Septic.GapDegree
import Septic.CanonicalBounds

/-! Записка 45. Нижние границы рода как существование различных
лакун в каждой точке. Включено доказательство существования места. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

def HasGaps (F : Type) [Field F] [Algebra F M] (v : Valuation M ℤᵐ⁰) (n : ℕ) :=
  ∃ T : Finset ℕ, T.card = n ∧ ∀ i ∈ T, IsGap F v i

theorem gaps_from_bounds (h : ∀ g, GapBound F v g → n ≤ g) : HasGaps F v n := by
  have he (m : ℕ) (hm : m ≤ n) : HasGaps F v m := by
    induction m with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ m ih =>
      obtain ⟨T,ht,hT⟩ := ih (by omega)
      have hh : ∃ a, IsGap F v a ∧ a ∉ T := by
        by_contra! hh
        have hle := h m ⟨T,ht.le,hh⟩
        omega
      obtain ⟨a,ha,h₁⟩ := hh
      refine ⟨insert a T,by rw [card_insert_of_notMem h₁,ht],?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ha
      · exact hT i hi
  exact he n le_rfl

def GenusBounds (F M : Type) [Field F] [Field M] [Algebra F M] (H : Prop) : Prop :=
  (∃ v : Valuation M ℤᵐ⁰, CurvePlace F v) ∧
  ∀ v : Valuation M ℤᵐ⁰, CurvePlace F v → HasGaps F v 12 ∧ (H → HasGaps F v 15)

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M)
include h

theorem CurveField.has_place : ∃ v, CurvePlace F (M := M) v := by
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨x,hx,_⟩ := moving_transcendental hd
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨S,hS,he⟩ := zero_divisor hx (finite_parameter h.fg h.trdeg hx)
  obtain ⟨v,hv⟩ := nonempty_of_ne_empty (s := S) (by
    intro hz
    rw [hz,sum_empty] at he
    have hh := Module.finrank_pos (R := F⟮x⟯) (M := M)
    omega)
  exact ⟨v,((hS v).mp hv).1⟩

theorem CurveField.genus_bounds {H : Prop} (hc : CanonicalBounds F M H) :
    GenusBounds F M H := by
  obtain ⟨d,hd⟩ := hc.1
  refine ⟨h.has_place,fun v hv => ?_⟩
  have hh (g : ℕ) (hg : GapBound F v g) :=
    (hc.2 d hd).2.2 g (h.canonical_le_of_gaps hv hd hg)
  exact ⟨gaps_from_bounds (fun g hg => (hh g hg).1),
    fun he => gaps_from_bounds (fun g hg => (hh g hg).2 he)⟩

end Septic
