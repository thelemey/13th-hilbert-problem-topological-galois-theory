import Septic.LineFiber

/-! Записка 51. Вторая оценка (4). Значения одной функции в полюсах семи функций. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}

def poleImages (F : Type) [Field F] [Algebra F M] (X : Label → M) (i : Label) : Set (Option F) :=
  {a | ∃ v, CurvePlace F v ∧ 0 < mult (X i) a v ∧ ∃ j, 1 < v (X j)}

theorem pole_images_bound [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hx : ∀ i, Transcendental F (X i)) (hd : ∀ i, finrank F⟮X i⟯ M ≤ n) (i : Label) :
    (poleImages F X i).Finite ∧ (poleImages F X i).ncard ≤ 7*n := by
  choose S hs using fun j => fiber_support h (hx j) none
  let T := univ.biUnion S
  have hh : T.card ≤ 7*n := by
    refine card_biUnion_le.trans ?_
    have he := sum_le_sum (s:=univ) (fun j _ => (hs j).card_le.trans (hd j))
    simpa [Label] using he
  have hv (v) (hv : v ∈ T) : CurvePlace F v := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    exact ((hs j).mem _ |>.mp hj).1
  choose f hf using fun w : T => mult_exists h (hv w w.property) (hx i)
  have he : poleImages F X i ⊆ Set.range f := by
    rintro a ⟨v,hv',ha,j,hj⟩
    have hm : v ∈ T := mem_biUnion.mpr ⟨j,mem_univ _,((hs j).mem _).mpr
      ⟨hv',at_infinity.mpr hj⟩⟩
    exact ⟨⟨v,hm⟩,mult_unique hv' (hx i) (hf ⟨v,hm⟩) ha⟩
  refine ⟨(Set.finite_range f).subset he, (Set.ncard_le_ncard he).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (s:=Set.univ) (f:=f) (Set.finite_univ)).trans ?_
  simpa using hh

end Septic.Parameters
