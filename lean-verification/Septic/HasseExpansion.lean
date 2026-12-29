import Septic.HasseSorted

/-! Записка 55. §5. Разложение кососимметрической формы по минорам матрицы её аргументов. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {four : Bool} {M : Type} [Field M]

abbrev Alt (M : Type) [Field M] (four : Bool) :=
  (PowerIndex → M) [⋀^Positions four]→ₗ[M] M

def evaluatePart (M : Type) [Field M] (I : Parts four) :
    (PowerIndex → M) →ₗ[M] (Positions four → M) where
  toFun x := x ∘ pick I
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def coordinate (M : Type) [Field M] (I : Parts four) : Alt M four :=
  Matrix.detRowAlternating.compLinearMap (evaluatePart M I)

theorem coordinate_det (I : Parts four) (v : Positions four → PowerIndex → M) :
    coordinate M I v = (Matrix.of fun a b => v b (pick I a)).det :=
  Matrix.det_transpose _

theorem coordinate_self (M : Type) [Field M] (I : Parts four) :
    coordinate M I (standard M I) = 1 := by
  rw [coordinate_det,← Matrix.det_one (n:=Positions four) (R:=M)]
  congr 1
  ext i j
  simp only [Matrix.of_apply,standard,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,
    (pick_injective I).eq_iff]

theorem coordinate_other (M : Type) [Field M] {I J : Parts four} (h : I ≠ J) :
    coordinate M I (standard M J) = 0 := by
  have hn : ¬ I.val ⊆ J.val := fun he => h (Subtype.ext (eq_of_subset_of_card_le he
    (by rw [(mem_powersetCard.mp I.property).2,(mem_powersetCard.mp J.property).2])))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  rw [← pick_image I] at hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  rw [coordinate_det]
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro b
  have hi : pick I a ≠ pick J b := fun he => hx' (show (pick I a).val ∈ J.val by
    rw [he];exact pick_mem J b)
  simp [standard,Pi.basisFun_apply,Pi.single_apply,hi]

theorem alt_sum_apply {α : Type} (s : Finset α) (F : α → Alt M four)
    (v : Positions four → PowerIndex → M) :
    (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,sum_insert h,AlternatingMap.add_apply,ih]

theorem alt_expansion (A : Alt M four) :
    A = ∑ I : Parts four, A (standard M I) • coordinate M I := by
  apply sorted_ext
  intro I
  rw [alt_sum_apply,sum_eq_single I]
  · rw [AlternatingMap.smul_apply,coordinate_self,smul_eq_mul,mul_one]
  · intro J _ h
    rw [AlternatingMap.smul_apply,coordinate_other M h,smul_zero]
  · simp

theorem minors_expansion (A : Alt M four) (v : Positions four → PowerIndex → M) :
    A v = ∑ I : Parts four, A (standard M I) * (Matrix.of fun a b => v b (pick I a)).det := by
  conv_lhs => rw [alt_expansion A,alt_sum_apply]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,coordinate_det]

end Septic.HasseWitt
