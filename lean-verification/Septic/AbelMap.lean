import Septic.ChordFormula
import Septic.ChordDivisor

/-! Записка 49, §7. Гомоморфизм группы точек короткой модели в группу классов её поля функций. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
variable {s t c d e f : F} {u r : Place F M}
variable [CharZero F] [CharZero M] [IsAlgClosed F]

namespace Chart

noncomputable def place (h : Chart p x y o) : (model p).toAffine.Point → Place F M
  | .zero => o
  | .some ha => (h.center (on_short ha)).choose

variable (h : Chart p x y o)

theorem at_some (ha : (model p).toAffine.Nonsingular a b) :
    Center x y o (h.place (Point.some ha)) a b :=
  (h.center (on_short ha)).choose_spec

noncomputable def abel (h : Chart p x y o) (P : (model p).toAffine.Point) : Pic0 F M :=
  pairClass (h.place P) o

theorem abel_zero : h.abel 0 = 0 := pairClass_self o

theorem abel_opposite (ha : (model p).toAffine.Nonsingular a b) (hc : (model p).toAffine.Nonsingular c d)
    (hx : a = c) (hy : b = (model p).toAffine.negY c d) :
    h.abel (Point.some ha) + h.abel (Point.some hc) = 0 := by
  subst c
  rw [short_negative] at hy
  have he : d = -b := by rw [hy,neg_neg]
  clear hy
  subst d
  exact h.vertical (h.at_some ha) (h.at_some hc)

theorem abel_sum (ha : (model p).toAffine.Nonsingular a b) (hc : (model p).toAffine.Nonsingular c d)
    (hne : ¬(a = c ∧ b = (model p).toAffine.negY c d)) :
    h.abel (Point.some (nonsingular_add ha hc hne)) =
      h.abel (Point.some ha) + h.abel (Point.some hc) := by
  let m := (model p).toAffine.slope a c b d
  let T := nonsingular_negAdd ha hc hne
  have hu := h.chord (h.at_some ha) (h.at_some hc) (h.at_some T)
    (s := m) (t := b-m*a) (by ring) (chord_second ha hc hne rfl)
    (by change m*(_-a)+b = _; ring)
    (h.toModelField.chord_product ha hc hne rfl rfl rfl)
  have hv := h.abel_opposite (nonsingular_add ha hc hne) T rfl rfl
  exact add_right_cancel (hv.trans hu.symm)

theorem abel_add (P Q : (model p).toAffine.Point) : h.abel (P+Q) = h.abel P + h.abel Q := by
  cases P with
  | zero => rw [show (Point.zero : (model p).toAffine.Point) = 0 from rfl,zero_add,h.abel_zero,zero_add]
  | @some a b ha =>
    cases Q with
    | zero => rw [show (Point.zero : (model p).toAffine.Point) = 0 from rfl,add_zero,h.abel_zero,add_zero]
    | @some c d hc =>
      by_cases he : a = c ∧ b = (model p).toAffine.negY c d
      · rw [Point.add_of_Y_eq he.1 he.2,h.abel_zero,h.abel_opposite ha hc he.1 he.2]
      rw [Point.add_some he,h.abel_sum ha hc he]

noncomputable def abelHom (h : Chart p x y o) : (model p).toAffine.Point →+ Pic0 F M :=
  ⟨⟨h.abel,h.abel_zero⟩,h.abel_add⟩

end Chart

end Septic.Pic
