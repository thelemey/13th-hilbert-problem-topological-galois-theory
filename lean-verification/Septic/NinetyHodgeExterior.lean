import Septic.NinetyHodgeRebuild

/-! Записка 52. §4. Изоморфизм третьей внешней степени стандартного представления с ядром стягивания. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

theorem ordered_set (a b c : Label) (hab : a < b) (hbc : b < c) :
    ∃ T : LabelSet 3, triLabels T 0 = a ∧ triLabels T 1 = b ∧ triLabels T 2 = c := by
  let v : Fin 3 → Label := ![a,b,c]
  have hv : StrictMono v := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hab
    · exact hbc
  let T : LabelSet 3 := ⟨univ.image v,by rw [card_image_of_injective _ hv.injective]; simp⟩
  have he : v = ⇑(triLabels T) := Finset.orderEmbOfFin_unique T.property
    (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) hv
  exact ⟨T,(congrFun he 0).symm,(congrFun he 1).symm,(congrFun he 2).symm⟩

theorem axis_kronecker (k : Type) [Field k] (T S : LabelSet 3)
    (ht : ∀ i, triLabels T i < 6) :
    components k (axisWedge k S) (triLabels T 0) (triLabels T 1) (triLabels T 2) =
      if S = T then 1 else 0 := by
  rw [axisWedge,read_ordered,← triCoord_axes (k:=k) T S,triCoord_eq,triCoord_eq]
  have he (i j : Fin 3) : (project k (Ninety.axes k S i)).val (triLabels T j) =
      Ninety.axes k S i (triLabels T j) := project_small _ (ht j)
  simp only [Function.comp_apply,Submodule.subtype_apply,he]

theorem apply_terms {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (F : V →ₗ[k] W) (f : LabelSet 3 → k) (v : LabelSet 3 → V) :
    F (∑ T, f T • v T) = ∑ T, f T • F (v T) := by
  rw [map_sum]
  exact sum_congr rfl fun _ _ => map_smul F _ _

theorem rebuild_small (f : Tensor k) (a b c : Label) (hab : a < b) (hbc : b < c) (hc : c < 6) :
    components k (rebuild k f) a b c = f a b c := by
  obtain ⟨T,rfl,rfl,rfl⟩ := ordered_set a b c hab hbc
  have ht (i : Fin 3) : triLabels T i < 6 := by
    fin_cases i
    · exact hab.trans (hbc.trans hc)
    · exact hbc.trans hc
    · exact hc
  change components k (∑ S, f (triLabels S 0) (triLabels S 1) (triLabels S 2) •
    axisWedge k S) _ _ _ = _
  rw [apply_terms (components k)
    (fun S => f (triLabels S 0) (triLabels S 1) (triLabels S 2)) (axisWedge k)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fun S => axis_kronecker k T S ht]
  simp

theorem basis_sorted : ∀ i, (basisTriples i).1 < (basisTriples i).2.1 ∧
    (basisTriples i).2.1 < (basisTriples i).2.2 ∧ (basisTriples i).2.2 < 6 := by
  decide +kernel

theorem rebuild_right [CharZero k] (f : cube k) : embed k (rebuild k f.val) = f := by
  apply restrict_injective
  funext i
  exact rebuild_small f.val _ _ _ (basis_sorted i).1 (basis_sorted i).2.1 (basis_sorted i).2.2

noncomputable def exteriorEquiv (k : Type) [Field k] [CharZero k] :
    Exterior k ≃ₗ[k] cube k :=
  { embed k with
    invFun := fun f => rebuild k f.val
    left_inv := rebuild_left
    right_inv := rebuild_right }

end Hodge

end Septic.Ninety
