import Septic.ModelField
import Septic.PicardFactor

/-! Записка 49, §7. Регулярная форма dx/y и полугруппа полярных порядков дают точное значение рода. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic

theorem ModelField.genus [CharZero F] [CharZero M] [IsAlgClosed F] (h : ModelField p x y) :
    gapGenus F M = 1 := by
  have hc := h.quadratic.1
  obtain ⟨v,hv,hx,hy⟩ := h.infinity
  apply le_antisymm
  · rw [hc.genus_eq hv]
    have hi : {n | IsGap F v n} ⊆ ({1} : Set ℕ) := by
      intro n hn
      obtain ⟨hp,he⟩ := hn
      have hh : ¬ 2 ≤ n := fun hle => he (poles_after_one hx hy n hle)
      exact Set.mem_singleton_iff.mpr (by omega)
    exact (Set.ncard_le_ncard hi (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  obtain ⟨d,hd⟩ := hc.derivation
  have hr := regular_model hc hd h.good.1 h.good.2 (Point.some h.point)
  have hn : rate d (Point.some h.point) ≠ 0 := div_ne_zero (hc.derivative_ne hd h.moves) h.nz
  simpa using hc.forms_le hd (u := fun _ : Unit => rate d (Point.some h.point))
    (fun _ => hr) (linearIndependent_unique _ hn)

noncomputable def coordinates {W : WeierstrassCurve F} (P : Points W M) :
    IntermediateField F M := adjoin F ({abscissa P,ordinate P} : Set M)

theorem coordinates_model (hp : p ≠ 0) (hp' : p ≠ 1728)
    {P : Points (model p) M} (hm : Moves F P) :
    ∃ a b : coordinates P, ModelField p a b ∧ (a:M) = abscissa P ∧ (b:M) = ordinate P := by
  obtain ⟨r,hr,ht⟩ := hm
  cases P with
  | zero => cases hr
  | @some x y h =>
    change some x = some r at hr
    obtain rfl := Option.some.inj hr
    let D := adjoin F ({x,y} : Set M)
    let u : D := ⟨x,subset_adjoin F _ (by simp)⟩
    let v : D := ⟨y,subset_adjoin F _ (by simp)⟩
    refine ⟨u,v,⟨⟨hp,hp'⟩,?_,?_,?_⟩,rfl,rfl⟩
    · exact ((model p).toAffine.baseChange_nonsingular u v D.val.injective).mp h
    · exact fun hz => ht (hz.algHom D.val)
    rw [pair_generates_iff]
    apply lift_injective D
    rw [lift_adjoin,lift_top,Set.image_insert_eq,Set.image_singleton]

theorem coordinates_factor [CharZero F] [CharZero M] [IsAlgClosed F]
    (hp : p ≠ 0) (hp' : p ≠ 1728) {P : Points (model p) M} (hm : Moves F P)
    {K : IntermediateField F M} (hK : CurveField F K) (hle : coordinates P ≤ K) :
    CurveField F (coordinates P) ∧ gapGenus F (coordinates P) = 1 ∧
      Factor (Pic0 F (coordinates P)) (Pic0 F K) := by
  obtain ⟨a,b,h,_,_⟩ := coordinates_model hp hp' hm
  exact ⟨h.quadratic.1,h.genus,picard_factor h.quadratic.1 hK (inclusion hle)⟩

end Septic.Pic
