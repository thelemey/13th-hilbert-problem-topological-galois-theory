import Septic.DifferenceTest
import Septic.PreparedFour

/-! Записка 49, §§6 и 8. Применение критерия к каждому слою.
Справа годится как кривая, независимая от двух модулей, так и
семёрка ранга три из контрольного примера. -/
namespace Septic
open IntermediateField WeierstrassCurve Twist
open scoped IntermediateField Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b c : M} {U W : Diagram.Form M} {z : Diagram.Row M} {D : IntermediateField k M}

theorem some_cross_moves (hr : crossRank k t ≠ 0) :
    ∃ i, Transcendental k (normalized t i) := by
  by_contra! h
  have he : crossField k t ≤ algebraicClosure k M := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact mem_algebraicClosure_iff.mpr (not_not.mp (h i))
  have hl := trdeg_le_of_injective (inclusion he) (inclusion he).injective
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic k (algebraicClosure k M))]
    at hl
  exact hr (le_zero_iff.mp hl)

namespace Diagram
variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem Prepared.difference (h : Prepared D x t U W z)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hm : Algebra.trdeg k M = 3) (hs : SimpleHessian t)
    (ht : ((∀ m, t m ∈ D) ∧ crossRank k t ≠ 0) ∨ crossRank k t = 3)
    (i l n : Fin 3) (hil : i ≠ l) (hn : n = i ∨ n = l)
    (P : Label → (model (familyJ U W z n)).toAffine.Point)
    (hP : Cubic.Shifted P x) (hT : Cubic.Shifted P t) :
    ∃ m, Cubic.Moves (pairBase k (familyJ U W z i) (familyJ U W z l)) (P m-P 0) := by
  let F := pairBase k (familyJ U W z i) (familyJ U W z l)
  obtain ⟨hb,hd,hf,hD,_,hv⟩ := h.fiber_movement hm (septic_crossRank hi hx hm) i l hil
  have hw : ∃ m, Transcendental F (normalized t m) := by
    rcases ht with ⟨ht,hr⟩ | hr
    · obtain ⟨m,hm⟩ := some_cross_moves hr
      have hh (i j) := D.sub_mem (ht i) (ht j)
      exact ⟨m,hD _ (D.div_mem (D.mul_mem (hh _ _) (hh _ _))
        (D.mul_mem (hh _ _) (hh _ _))) hm⟩
    · exact cross_moving F hb hr
  let A := k⟮familyJ U W z i,familyJ U W z l⟯
  have hj : familyJ U W z n ∈ A :=
    subset_adjoin k _ (by rcases hn with rfl | rfl <;> simp)
  have he : familyJ U W z n ∈ F :=
    (algebraicClosure A M).algebraMap_mem (⟨_,hj⟩ : A)
  exact Cubic.difference_test hd hf (base_model (⟨_,he⟩ : F)) hP hT hv hw
    (septic_hamilton hx) hs

end Diagram
end Septic
