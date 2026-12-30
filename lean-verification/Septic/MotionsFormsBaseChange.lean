import Septic.MotionsLinearRelations
import Mathlib.RingTheory.MvPolynomial.Tower

/-! Записка 61. §6. Перенос соотношений при произвольной замене поля коэффициентов. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k I J : Type} [Field k]
    {H : J → MvPolynomial I k} {d : J → ℕ} {P : MvPolynomial I k}
variable {M : Type} [Field M] [Algebra k M] {y : J → M}
open scoped TensorProduct

theorem forms_eval_map (H : J → MvPolynomial I k) (Q : MvPolynomial J k) :
    aeval (fun j => MvPolynomial.map (algebraMap k M) (H j))
      (MvPolynomial.map (algebraMap k M) Q) = MvPolynomial.map (algebraMap k M) (aeval H Q) := by
  rw [aeval_map_algebraMap]
  exact (comp_aeval_apply H (mapAlgHom (Algebra.ofId k M)) Q).symm

theorem extended_functional {L : MvPolynomial I k →ₗ[k] M}
    (hL : ∀ Q : MvPolynomial J k, L (aeval H Q) = aeval y Q) (Q : MvPolynomial J M) :
    linearExtension L (aeval (fun j => MvPolynomial.map (algebraMap k M) (H j)) Q) =
      aeval y Q := by
  obtain ⟨t,rfl⟩ := (algebraTensorAlgEquiv k M).surjective Q
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht,map_add]
  | tmul c p =>
    rw [algebraTensorAlgEquiv_tmul,map_smul,forms_eval_map,linearExtension_apply,hL,
      map_smul,aeval_map_algebraMap,smul_eq_mul]

theorem forms_base_change
    (hy : RingHom.ker (aeval (R:=k) H) ≤ RingHom.ker (aeval (R:=k) y)) :
    RingHom.ker (aeval (R:=M) (fun j => MvPolynomial.map (algebraMap k M) (H j))) ≤
      RingHom.ker (aeval (R:=M) y) := by
  obtain ⟨L,hL⟩ := linear_factor (aeval (R:=k) H).toLinearMap (aeval (R:=k) y).toLinearMap
    (fun _ hp => hy hp)
  intro P hp
  rw [RingHom.mem_ker,← extended_functional (H:=H) (y:=y) (L:=L) hL,
    RingHom.mem_ker.mp hp,map_zero]

end Septic.Motions
