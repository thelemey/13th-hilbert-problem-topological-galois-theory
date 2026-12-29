import Septic.AbelMap
import Septic.PlaceValue
import Septic.PlaceSpan

/-! Записка 49, §7. На короткой модели отображение Абеля отождествляет точки с группой классов степени нуль. -/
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
variable (h : Chart p x y o)

theorem place_onto : Function.Surjective h.place := by
  intro w
  by_cases hw : w = o
  · exact ⟨0,hw.symm⟩
  have hn : w.val ≠ o.val := fun he => hw (Subtype.ext he)
  have hc := h.toModelField.quadratic.1
  obtain ⟨a,ha⟩ := value_exists (w := w) hc (h.xPole.2.2 _ w.property hn)
  obtain ⟨b,hb⟩ := value_exists (w := w) hc (h.yPole.2.2 _ w.property hn)
  have he := value_model h.toModelField.equation ha hb
  letI := model_elliptic h.good.1 h.good.2
  have ht : (model p).toAffine.Nonsingular a b := by
    rw [← equation_iff_nonsingular,equation_iff]
    simpa [model,short,toAffine,OnModel] using he
  exact ⟨Point.some ht,(h.centers_unique he (value_iff.mp ha) (value_iff.mp hb) (h.at_some ht)).symm⟩

theorem abel_injective : Function.Injective h.abelHom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P he
  cases P with
  | zero => rfl
  | some ha =>
    have hg : 0 < gapGenus F M := by rw [h.toModelField.genus]; decide
    exact (pairClass_ne h.toModelField.quadratic.1 hg (h.at_some ha).finite he).elim

theorem abel_surjective : Function.Surjective h.abelHom := by
  apply pic_range _ o
  intro w
  obtain ⟨P,rfl⟩ := h.place_onto w
  exact ⟨P,rfl⟩

noncomputable def abelEquiv (h : Chart p x y o) : (model p).toAffine.Point ≃+ Pic0 F M :=
  AddEquiv.ofBijective h.abelHom ⟨h.abel_injective,h.abel_surjective⟩

theorem abel_formula (P : (model p).toAffine.Point) :
    h.abelEquiv P = pairClass (h.place P) o := rfl

end Chart

end Septic.Pic
