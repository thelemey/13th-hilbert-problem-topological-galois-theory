import Septic.DiagramSample
import Septic.DiagramQuartic

/-! Записка 47. Прямые проверки трёх корней, квартик ветвления
и обеих координат восьмой точки, включая первые производные. -/
namespace Septic.Diagram.Sample

theorem top_det : (determinant rightForm).fst ≠ 0 := by decide +kernel

theorem distinct_branches : ∀ i j, i ≠ j → (branches i).fst ≠ (branches j).fst :=
  by decide +kernel

theorem det_forms : ∀ i, determinant (forms i) = 0 := by decide +kernel

theorem resultant_lead : (baseResultant leftForm rightForm).fst ≠ 0 := by decide +kernel

theorem eighth_sum : eighthX * baseResultant leftForm rightForm +
    nextResultant leftForm rightForm = 0 := by decide +kernel

theorem eighth_separate : ∀ i, eighthX.fst ≠ (roots i).fst := by decide +kernel

theorem eighth_common :
    atPair leftForm eighthX eighthT = 0 ∧ atPair rightForm eighthX eighthT = 0 := by
  decide +kernel

theorem eighth_minor :
    (normal (specialize leftForm eighthX) (specialize rightForm eighthX) 0).fst ≠ 0 :=
  by decide +kernel

theorem quartic_data : ∀ i j, branchQuartic (forms i) j = quartics i j := by decide +kernel

theorem quartic_eq (i : Fin 3) : branchQuartic (forms i) = quartics i :=
  funext (quartic_data i)

theorem quartic_good : ∀ i, (jDen (quartics i)).fst ≠ 0 ∧
    (muDen (quartics i) eighthX).fst ≠ 0 := by decide +kernel

theorem j_equations : ∀ i, jValues i * jDen (quartics i) =
    6912 * invariantI (quartics i)^3 := by decide +kernel

theorem mu_equations : ∀ i, muValues i * muDen (quartics i) eighthX =
    quarticHessian (quartics i) eighthX ^ 2 := by decide +kernel

theorem j_separate : ∀ i j, i ≠ j → (jValues i).fst ≠ (jValues j).fst := by decide +kernel

end Septic.Diagram.Sample
