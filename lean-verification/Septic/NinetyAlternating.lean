import Septic.TripleBalance
import Septic.NinetySpectrum

/-! Записка 52. Координаты знакопеременной трёхлинейной формы по 35 тройкам. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]

abbrev Triform (k : Type) [Field k] := (Label → k) [⋀^Fin 3]→ₗ[k] k

noncomputable def axes (k : Type) [Field k] (T : LabelSet 3) : Fin 3 → Label → k :=
  (Pi.basisFun k Label) ∘ triLabels T

theorem triple_perm (v : Fin 3 → Label) (hv : Function.Injective v) :
    ∃ (T : LabelSet 3) (σ : Equiv.Perm (Fin 3)), v = triLabels T ∘ σ := by
  let T : LabelSet 3 := ⟨univ.image v,by rw [card_image_of_injective _ hv]; simp⟩
  have hh (i : Fin 3) : v i ∈ Set.range (triLabels T) := by
    rw [triLabels_range]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  choose p hp using hh
  have hi : Function.Injective p := fun i j h =>
    hv ((hp i).symm.trans ((congrArg (triLabels T) h).trans (hp j)))
  exact ⟨T,Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),funext fun i => (hp i).symm⟩

theorem triform_ext {f g : Triform k} (h : ∀ T, f (axes k T) = g (axes k T)) : f = g := by
  apply (Pi.basisFun k Label).ext_alternating
  intro v hv
  obtain ⟨T,σ,rfl⟩ := triple_perm v hv
  change f (axes k T ∘ σ) = g (axes k T ∘ σ)
  rw [AlternatingMap.map_perm,AlternatingMap.map_perm,h]

noncomputable def triCoord (k : Type) [Field k] (T : LabelSet 3) : Triform k :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => LinearMap.proj (triLabels T i))

theorem triCoord_eq (T : LabelSet 3) (v : Fin 3 → Label → k) :
    triCoord k T v = (of fun i j => v i (triLabels T j)).det := rfl

theorem triCoord_axes (T S : LabelSet 3) :
    triCoord k T (axes k S) = if S = T then 1 else 0 := by
  rw [triCoord_eq]
  split_ifs with h
  · subst S
    suffices (of fun i j => axes k T i (triLabels T j)) = 1 by rw [this,det_one]
    ext i j
    simp [axes,Pi.basisFun_apply,Pi.single_apply,one_apply,eq_comm]
  have hh : ¬T.val ⊆ S.val := fun ht =>
    h (Subtype.ext (eq_of_subset_of_card_le ht (by rw [T.property,S.property])).symm)
  obtain ⟨i,hi,hni⟩ := not_subset.mp hh
  have hx : i ∈ Set.range (triLabels T) := by rw [triLabels_range]; exact hi
  obtain ⟨j,rfl⟩ := hx
  apply det_eq_zero_of_column_eq_zero j
  intro r
  have hn : triLabels T j ≠ triLabels S r := by
    intro he
    apply hni
    change triLabels T j ∈ (S.val : Set Label)
    rw [← triLabels_range]
    exact ⟨r,he.symm⟩
  simp [axes,Pi.basisFun_apply,Pi.single_apply,hn]

theorem triform_sum {α : Type} (s : Finset α) (F : α → Triform k)
    (v : Fin 3 → Label → k) : (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,AlternatingMap.add_apply,ih]

theorem triform_expansion (f : Triform k) (v : Fin 3 → Label → k) :
    f v = ∑ T, triCoord k T v * f (axes k T) := by
  have he : f = ∑ T, f (axes k T) • triCoord k T := by
    apply triform_ext
    intro S
    rw [triform_sum]
    simp [AlternatingMap.smul_apply,triCoord_axes]
  conv_lhs => rw [he,triform_sum]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,mul_comm]

end Septic.Ninety
