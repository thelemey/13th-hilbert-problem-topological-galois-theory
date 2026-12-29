import Septic.FrobeniusAugmentation

/-! Записка 54. §6. Проекции координатных векторов, перестановки и формула свёртки с нулевой суммой. -/
namespace Septic.Frobenius
open Finset Module
open scoped Classical
variable {k : Type} [Field k] [CharP k 17]

noncomputable def axis (k : Type) [Field k] [CharP k 17] (i : Label) : U k :=
  center k (Pi.single i 1)

theorem axis_val (i j : Label) :
    (axis k i).val j = (if j = i then 1 else 0) - (1:k)/7 := by
  change (Pi.single i (1:k) : Label → k) j - (∑ l : Label, (Pi.single i (1:k) : Label → k) l) / 7 = _
  simp [Pi.single_apply]

theorem axis_sum (u : U k) : ∑ i, u.val i • axis k i = u := by
  have he : ∑ i, u.val i • (Pi.single i (1:k) : Label → k) = u.val := by
    funext j
    simp [sum_apply,Pi.single_apply]
  simp only [axis,← map_smul,← map_sum,he,center_fix]

noncomputable def permute (k : Type) [Field k] (g : Equiv.Perm Label) : U k →ₗ[k] U k where
  toFun u := ⟨u.val ∘ g.symm,(Equiv.sum_comp g.symm u.val).trans u.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharP k 17] in
theorem permute_val (g : Equiv.Perm Label) (u : U k) (i : Label) :
    (permute k g u).val (g i) = u.val i := congrArg u.val (g.symm_apply_apply i)

theorem permute_center (g : Equiv.Perm Label) (u : Label → k) :
    permute k g (center k u) = center k (u ∘ g.symm) := by
  apply Subtype.ext
  funext i
  change u (g.symm i) - (∑ j, u j) / 7 = u (g.symm i) - (∑ j, u (g.symm j)) / 7
  rw [Equiv.sum_comp]

theorem permute_axis (g : Equiv.Perm Label) (i : Label) :
    permute k g (axis k i) = axis k (g i) := by
  apply Subtype.ext
  funext l
  obtain ⟨j,rfl⟩ := g.surjective l
  simp only [permute_val,axis_val,g.injective.eq_iff]

theorem axis_contract {E : Type} [AddCommGroup E] [Module k E] (i : Label)
    (w : Label → E) (hw : ∑ j, w j = 0) :
    ∑ j, (axis k j).val i • w j = w i := by
  simp only [axis_val,sub_smul,sum_sub_distrib,← smul_sum,hw,smul_zero,sub_zero]
  simp [ite_smul]

end Septic.Frobenius
