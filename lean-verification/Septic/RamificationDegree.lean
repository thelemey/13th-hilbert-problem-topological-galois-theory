import Septic.RamificationTerm

/-! Записки 45–46. Формула Римана–Гурвица для отображения на
проективную прямую в терминах степени канонического дивизора. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {R : Subalgebra F M} {d : Derivation F M M} {π : M}

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
    (hx : Transcendental F x)
include h hd hx

omit hd in
theorem CurveField.ramification_degree (hs : CanonicalSupport d S)
    (hp : Supported F S x) (hh : Supported F S (d x)) :
    ∑ v ∈ S, ramificationTerm d x v =
      canonicalDegree d + 2 * (Module.finrank F⟮x⟯ M : ℤ) := by
  rw [← h.degree hs.valid hp hx,hs.degree]
  simp only [ramificationTerm,sum_add_distrib,← mul_sum,h.sum hs.valid hh,
    add_zero,mapDegree,id_eq,Nat.cast_sum]

theorem CurveField.ramification_support :
    ∃ T : Finset (Valuation M ℤᵐ⁰), (∀ v ∈ T, CurvePlace F v) ∧
      (∀ v, CurvePlace F v → ramificationTerm d x v ≠ 0 → v ∈ T) ∧
      ∑ v ∈ T, ramificationTerm d x v =
        canonicalDegree d + 2 * (Module.finrank F⟮x⟯ M : ℤ) := by
  classical
  obtain ⟨A,hA⟩ := h.canonical_support hd
  obtain ⟨B,hB,hb⟩ := h.support {x,d x}
  have ht : ∀ v ∈ A ∪ B, CurvePlace F v := by
    intro v hv
    exact (mem_union.mp hv).elim (hA.valid v) (hB v)
  have hc := hA.enlarge ht subset_union_left
  have hp : Supported F (A ∪ B) x := fun v hv hn =>
    mem_union_right _ (hb x (by simp) v hv hn)
  have hh : Supported F (A ∪ B) (d x) := fun v hv hn =>
    mem_union_right _ (hb (d x) (by simp) v hv hn)
  refine ⟨A ∪ B,ht,?_,h.ramification_degree hx hc hp hh⟩
  intro v hv hn
  by_contra he
  have h₁ := not_ne_iff.mp (mt (hc.cover v hv) he)
  have h₂ := not_ne_iff.mp (mt (hp v hv) he)
  have h₃ := not_ne_iff.mp (mt (hh v hv) he)
  exact hn (by simp [ramificationTerm,poleOrder,h₁,h₂,h₃])

theorem CurveField.ramification_le (hs : ∀ v ∈ S, CurvePlace F v) :
    ∑ v ∈ S, ramificationTerm d x v ≤
      canonicalDegree d + 2 * (Module.finrank F⟮x⟯ M : ℤ) := by
  classical
  obtain ⟨T,ht,hc,he⟩ := h.ramification_support hd hx
  have hh : ∑ v ∈ S ∪ T, ramificationTerm d x v =
      ∑ v ∈ T, ramificationTerm d x v := by
    symm
    refine sum_subset subset_union_right fun v hv hn => ?_
    have hp := hs v ((mem_union.mp hv).resolve_right hn)
    exact not_ne_iff.mp (mt (hc v hp) hn)
  rw [← he,← hh]
  apply sum_le_sum_of_subset_of_nonneg subset_union_left
  intro v hv _
  exact h.ramification_nonneg ((mem_union.mp hv).elim (hs v) (ht v)) hd hx

end Septic
