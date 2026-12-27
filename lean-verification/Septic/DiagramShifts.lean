import Septic.DiagramRatios
import Septic.ShiftRadicals

/-! Записка 47. Семь различных нулей дискриминантов в одной
переменной. Их различность следует из свободы второй координаты
нормали, а сопряжённость корней получается над полем матрицы. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

def shiftAt (A : Form M) (u : M) := chart A 1 * ratioAt A u + (ratioAt A u / 2)^2

def squareLabel (A : Form M) (u v : M) := v⁻¹ + ratioAt A u / 2

theorem DiagramAt.shift_mem (h : DiagramAt x T A) {u : M}
    (hu : u ∈ Set.range (algebraMap E M)) : shiftAt A u ∈ omitParameter E A 6 := by
  let D := omitParameter E A 6
  have hr := h.ratio_mem hu 6 (by decide)
  exact D.add_mem (D.mul_mem (omit_mem E A 6 5 (by decide)) hr)
    (D.toSubfield.pow_mem (D.div_mem hr (by simp)) 2)

theorem DiagramAt.shift_injective (h : DiagramAt x T A)
    (hi : AlgebraicIndependent E (parameters A))
    (hm : ∀ i, x i ∈ Set.range (algebraMap E M)) (hx : Function.Injective x) :
    Function.Injective (shiftAt A ∘ x) := by
  intro i l he
  by_contra hn
  let r := ratioAt A ∘ x
  have hd : r i - r l ≠ 0 := sub_ne_zero.mpr ((h.ratio_injective hi hm hx).ne hn)
  have he' : chart A 1 = ((r l / 2)^2 - (r i / 2)^2) / (r i - r l) := by
    apply (eq_div_iff hd).mpr
    change chart A 1 * r i + (r i / 2)^2 = chart A 1 * r l + (r l / 2)^2 at he
    linear_combination he
  let D := omitParameter E A 5
  have hr (m) : r m ∈ D := h.ratio_mem (hm m) 5 le_rfl
  have hs (m) : (r m / 2)^2 ∈ D := D.toSubfield.pow_mem (D.div_mem (hr m) (by simp)) 2
  apply omitted_trans hi 5
  apply algebraic_mem_of
  change chart A 1 ∈ D
  rw [he']
  exact D.div_mem (D.sub_mem (hs l) (hs i)) (D.sub_mem (hr i) (hr l))

theorem DiagramAt.square [CharZero M] (h : DiagramAt x T A)
    {u v : M} (hn : specialize A u 0 ≠ 0) (he : atPair A u v = 0) :
    squareLabel A u v ^ 2 = shiftAt A u - (-chart A 0) := by
  unfold atPair quad at he
  rw [h.specialized] at he
  have hv : v ≠ 0 := by intro hf; simp [hf,hn] at he
  unfold squareLabel shiftAt ratioAt
  field_simp
  linear_combination 4 * specialize A u 0 * he

end Septic.Diagram
