import Septic.ShiftExponential
import Mathlib.Tactic.ComputeDegree

/-! Записка 61, §1. Изоморфизм вычисления на размеченных корнях
и отличие входного сдвига от аффинного преобразования выхода. -/
namespace Septic.InputShift
open Polynomial
noncomputable section
variable {M : Type} [Field M] {x : Fin 7 → M}

def differences (M : Type) [Field M] : (Fin 7 → M) →ₗ[M] W M where
  toFun y i := y i.succ - y 0
  map_add' y z := by ext i; simp; ring
  map_smul' c y := by ext i; simp [mul_sub]

theorem differences_zero (y : Fin 7 → M) :
    differences M y = 0 ↔ ∃ c : M, ∀ i, y i = c := by
  constructor
  · intro h
    refine ⟨y 0,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact sub_eq_zero.mp (congrFun h i)
  · rintro ⟨c,h⟩
    ext i
    simp [differences,h]

def quotientValues (M : Type) [Field M] :
    ((Fin 7 → M) ⧸ LinearMap.ker (differences M)) ≃ₗ[M] W M :=
  (differences M).quotKerEquivOfSurjective (fun v =>
    ⟨Fin.cases 0 v,by ext i; simp [differences]⟩)

def samples (x : Fin 7 → M) : M[X] →ₗ[M] (Fin 7 → M) where
  toFun P i := P.eval (x i)
  map_add' P Q := by ext i; simp
  map_smul' c P := by ext i; simp [eval_smul]

theorem seven_zeros (hi : Function.Injective x) {P : M[X]} (hp : P.natDegree ≤ 6)
    (hz : ∀ i, P.eval (x i) = 0) : P = 0 := by
  classical
  by_contra hn
  have hs : (Finset.univ.image x).val ⊆ P.roots := by
    intro z h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp h)
    exact (mem_roots hn).mpr (hz i)
  have hc := card_le_degree_of_subset_roots hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hc
  omega

theorem simultaneous (P : M[X]) (t : M) (x : Fin 7 → M) :
    samples (fun i => x i-t) (taylor t P) = samples x P :=
  funext (fun i => taylor_eval_sub _ _ (x i))

theorem square_difference (x : Fin 7 → M) (t : M) :
    differences M (samples x (taylor t (X^2))) =
      differences M (samples x (X^2)) + (2*t) • differences M x := by
  ext i
  simp [differences,samples]
  ring

variable [CharZero M]

theorem square_not_affine (hi : Function.Injective x) {t : M} (ht : t ≠ 0) (a b : M) :
    ¬ ∀ i, (x i + t)^2 = a*(x i)^2 + b := by
  intro h
  have he : (X + C t)^2 - (C a * X^2 + C b) = 0 := by
    apply seven_zeros hi
    · compute_degree!
    · intro i
      simp [h]
  have hc := congrArg (fun P : M[X] => (derivative P).eval 0) he
  have hz : 2*t = 0 := by simpa [derivative_pow] using hc
  exact mul_ne_zero (by norm_num) ht hz

def evaluation (x : Fin 7 → M) : Module.End M (W M) :=
  (differences M).comp ((samples x).comp (reprPoly M))

theorem evaluation_coords (x : Fin 7 → M) (P : M[X]) (hp : P.natDegree ≤ 6) :
    evaluation x (coords M P) = differences M (samples x P) := by
  funext i
  simp [evaluation,differences,samples,repr_coords P hp]

theorem evaluation_bijective (hi : Function.Injective x) : Function.Bijective (evaluation x) := by
  have hj : Function.Injective (evaluation x) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    obtain ⟨c,hc⟩ := (differences_zero (samples x (reprPoly M v))).mp hv
    have hz : reprPoly M v - C c = 0 := by
      apply seven_zeros hi
      · rw [natDegree_sub_C]; exact repr_degree _
      · intro i; rw [eval_sub,eval_C,sub_eq_zero]; exact hc i
    rw [← coords_repr v,sub_eq_zero.mp hz,coords_constant]
  exact ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hj⟩

def evaluationIso (hi : Function.Injective x) :
    ((degreeLT M 7) ⧸ LinearMap.ker (project M)) ≃ₗ[M]
      ((Fin 7 → M) ⧸ LinearMap.ker (differences M)) :=
  ((quotientCoords M).trans (LinearEquiv.ofBijective (evaluation x)
    (evaluation_bijective hi))).trans (quotientValues M).symm

theorem evaluationIso_mk (hi : Function.Injective x) (P : degreeLT M 7) :
    evaluationIso hi (Submodule.Quotient.mk P) = Submodule.Quotient.mk (samples x P.val) := by
  apply (quotientValues M).injective
  simp only [evaluationIso,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact evaluation_coords x P.val (project_degree P)

end
end Septic.InputShift
