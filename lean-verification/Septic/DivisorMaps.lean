import Septic.PlaceMap

/-! Записка 49, §7. Обратный и прямой образы дивизоров степени нуль. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {S T : Finset (Valuation M ℤᵐ⁰)} {f : Valuation M ℤᵐ⁰ → ℤ}
    {K : Type} [Field K] [Algebra F K] [Algebra M K]
    {w : Valuation K ℤᵐ⁰}

namespace Cover
variable (c : Cover F M K)

noncomputable def pushAt (Z : Div0 F K) (v : Valuation M ℤᵐ⁰) : ℤ :=
  if CurvePlace F v then ∑ w ∈ c.fiber v, Z.val w else 0

noncomputable def pullAt (Z : Div0 F M) (w : Valuation K ℤᵐ⁰) : ℤ :=
  if CurvePlace F w then ramIndex (c.lower w) w * Z.val (c.lower w) else 0

theorem push_mem (Z : Div0 F K) : c.pushAt Z ∈ zeroCycles F M := by
  obtain ⟨B,hB,_⟩ := Z.property
  let S := B.image c.lower
  have hs (v) (hv : v ∈ S) : CurvePlace F v := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (c.under _ (hB.valid w hw)).1
  have hh : Support F Z.val (S.biUnion c.fiber) := by
    refine ⟨fun _ hw => c.valid_union hs hw,?_⟩
    intro w hw
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (hB.cover _ hw),c.lies_over (valid Z hw)⟩
  refine ⟨S,⟨hs,?_⟩,?_⟩
  · intro v hv
    by_contra hn
    apply hv
    unfold pushAt
    split
    · rename_i h
      apply sum_eq_zero
      intro w hw
      by_contra h₀
      exact hn (mem_image.mpr ⟨w,hB.cover w h₀,c.lower_eq h hw⟩)
    rfl
  have he := Pic.total Z hh
  rw [sum_biUnion (c.disjoint hs)] at he
  exact (sum_congr rfl fun v hv => if_pos (hs v hv) :
    ∑ v ∈ S, c.pushAt Z v = ∑ v ∈ S, ∑ w ∈ c.fiber v, Z.val w).trans he

theorem pull_fiber (Z : Div0 F M) (hv : CurvePlace F v) :
    ∑ w ∈ c.fiber v, c.pullAt Z w = (finrank M K:ℤ)*Z.val v := by
  rw [← c.total v hv,sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [pullAt,if_pos ((c.above _ hv _).mp hw).1,c.lower_eq hv hw]

theorem pull_mem (Z : Div0 F M) : c.pullAt Z ∈ zeroCycles F K := by
  obtain ⟨S,hS,he⟩ := Z.property
  refine ⟨S.biUnion c.fiber,⟨fun _ hw => c.valid_union hS.valid hw,?_⟩,?_⟩
  · intro w hw
    unfold pullAt at hw
    split at hw
    · rename_i h
      exact mem_biUnion.mpr ⟨_,hS.cover _ (right_ne_zero_of_mul hw),c.lies_over h⟩
    contradiction
  rw [sum_biUnion (c.disjoint hS.valid),
    sum_congr rfl (fun v hv => c.pull_fiber Z (hS.valid v hv)),← mul_sum,he,mul_zero]

noncomputable def pushDiv : Div0 F K →+ Div0 F M where
  toFun Z := ⟨c.pushAt Z,c.push_mem Z⟩
  map_zero' := by
    apply Subtype.ext; funext v
    change c.pushAt 0 v = 0
    simp [pushAt]
  map_add' X Y := by
    apply Subtype.ext; funext v
    change c.pushAt (X+Y) v = c.pushAt X v + c.pushAt Y v
    simp only [pushAt,AddSubgroup.coe_add,Pi.add_apply,sum_add_distrib]
    split <;> simp

noncomputable def pullDiv : Div0 F M →+ Div0 F K where
  toFun Z := ⟨c.pullAt Z,c.pull_mem Z⟩
  map_zero' := by
    apply Subtype.ext; funext w
    change c.pullAt 0 w = 0
    simp [pullAt]
  map_add' X Y := by
    apply Subtype.ext; funext w
    change c.pullAt (X+Y) w = c.pullAt X w + c.pullAt Y w
    simp only [pullAt,AddSubgroup.coe_add,Pi.add_apply,mul_add]
    split <;> simp

end Cover

end Septic.Pic
