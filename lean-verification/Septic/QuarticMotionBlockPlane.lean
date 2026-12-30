import Septic.QuarticMotionCubic

/-! Записка 62. §6. Оператор блоковых средних по модулю общей константы. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

noncomputable def outerPart (q : Label → M) : (Label → M) →ₗ[M] (Label → M) where
  toFun z i := means q z (block q i) - means q z (block q 0)
  map_add' x y := by funext l;simp [add_sub_add_comm]
  map_smul' a x := by funext l;simp [mul_sub]

theorem outer_value (q z : Label → M) (l : Label) : outerPart q z l =
    means q z (block q l) - means q z (block q 0) := rfl

noncomputable def cubicDifference (q : Label → M) : (Fin 3 → M) →ₗ[M] (Label → M) where
  toFun p i := cubic p (q i) - cubic p (q 0)
  map_add' x y := by funext l;simp [cubic];ring
  map_smul' a x := by funext l;simp [cubic];ring

theorem cubic_injective (hc : (univ.image q).card = 4) :
    Function.Injective (cubicDifference q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  exact (cubic_constant hc (p:=p) (U:=cubic p (q 0)) (fun l =>
    sub_eq_zero.mp (congrFun h l))).1

variable [CharZero M]

theorem outer_range (hc : (univ.image q).card = 4) :
    LinearMap.range (outerPart q) = LinearMap.range (cubicDifference q) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨⟨p,b⟩,he⟩ := (cubic_bijective hc).2 (means q z)
    refine ⟨p,?_⟩
    funext l
    rw [outer_value,← he]
    change cubic p (q l) - cubic p (q 0) = cubic p (q l) + b - (cubic p (q 0) + b)
    ring
  rintro ⟨p,rfl⟩
  refine ⟨repeatBlocks q (fun t => cubic p t.val),?_⟩
  funext l
  rw [outer_value,means_repeat]
  rfl

theorem outer_rank (hc : (univ.image q).card = 4) :
    finrank M (LinearMap.range (outerPart q)) = 3 := by
  rw [outer_range hc,LinearMap.finrank_range_of_inj (cubic_injective hc),finrank_pi,
    Fintype.card_fin]

end Septic.QuarticMotion
