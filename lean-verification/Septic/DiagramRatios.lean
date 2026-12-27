import Septic.DiagramColumns

/-! Записка 47. Семь различных отношений vᵢ/uᵢ лежат в поле,
не содержащем двух свободных координат нормали. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

theorem range_member (D : IntermediateField E M) {a : M}
    (h : a ∈ Set.range (algebraMap E M)) : a ∈ D := by
  obtain ⟨b,rfl⟩ := h
  exact D.algebraMap_mem b

theorem DiagramAt.second_mem (h : DiagramAt x T A) (l : Label)
    (hl : 3 ≠ l) (hl' : 4 ≠ l) {u : M} (hu : u ∈ Set.range (algebraMap E M)) :
    specialize A u 1 ∈ omitParameter E A l := by
  let D := omitParameter E A l
  have hm := range_member D hu
  simp only [specialize,quad,transpose,h.fixed,one_mul]
  exact D.add_mem (D.add_mem (omit_mem E A l 3 hl)
    (D.mul_mem (omit_mem E A l 4 hl') hm)) (D.toSubfield.pow_mem hm 2)

theorem DiagramAt.ratio_injective (h : DiagramAt x T A)
    (hi : AlgebraicIndependent E (parameters A))
    (hm : ∀ i, x i ∈ Set.range (algebraMap E M)) (hx : Function.Injective x) :
    Function.Injective (ratioAt A ∘ x) := by
  intro i l he
  by_contra hn
  let D := omitParameter E A 0
  let r (i : Label) := A 1 0 * x i + A 2 0 * (x i)^2
  let v (i : Label) := specialize A (x i) 1
  have hr (m) : r m ∈ D := by
    have hu := range_member D (hm m)
    exact D.add_mem (D.mul_mem (omit_mem E A 0 1 (by decide)) hu)
      (D.mul_mem (omit_mem E A 0 2 (by decide)) (D.toSubfield.pow_mem hu 2))
  have hv (m) : v m ∈ D := h.second_mem _ (by decide) (by decide) (hm m)
  have he' : v i * (A 0 0 + r l) = v l * (A 0 0 + r i) := by
    have hh := (div_eq_div_iff (column_nonzero hi (hm i)) (column_nonzero hi (hm l))).mp he
    simpa only [v,specialize,quad,transpose,r,add_assoc] using hh
  have hz : v i - v l ≠ 0 := sub_ne_zero.mpr ((h.second_injective hi hm hx).ne hn)
  have hh : A 0 0 = (v l * r i - v i * r l) / (v i-v l) := by
    apply (eq_div_iff hz).mpr
    linear_combination he'
  apply omitted_trans hi 0
  apply algebraic_mem_of
  change A 0 0 ∈ D
  rw [hh]
  exact D.div_mem (D.sub_mem (D.mul_mem (hv l) (hr i)) (D.mul_mem (hv i) (hr l)))
    (D.sub_mem (hv i) (hv l))

theorem DiagramAt.ratio_mem (h : DiagramAt x T A) {u : M}
    (hu : u ∈ Set.range (algebraMap E M)) (l : Label) (hl : 5 ≤ l) :
    ratioAt A u ∈ omitParameter E A l := by
  let D := omitParameter E A l
  have hm := range_member D hu
  have hc : ∀ i : Label, i < 5 → i ≠ l := fun i hi => (hi.trans_le hl).ne
  apply D.div_mem _ (D.add_mem (D.add_mem (omit_mem E A l 0 (hc _ (by decide)))
    (D.mul_mem (omit_mem E A l 1 (hc _ (by decide))) hm))
    (D.mul_mem (omit_mem E A l 2 (hc _ (by decide))) (D.toSubfield.pow_mem hm 2)))
  exact h.second_mem _ (hc _ (by decide)) (hc _ (by decide)) hu

end Septic.Diagram
