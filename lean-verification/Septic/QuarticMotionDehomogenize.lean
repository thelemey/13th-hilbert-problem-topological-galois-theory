import Septic.QuarticMotionSeriesLayer
import Septic.MotionsInvariantScaling
import Septic.QuarticMotionRationalSplitting

/-! Записка 62. §9. Подстановка общей точки исключительной плоскости в начальную форму. -/
namespace Septic.QuarticMotion
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k]

noncomputable def chartVariables (k : Type) [Field k] : Fin 3 → MvPolynomial (Fin 2) k :=
  Fin.cons (α:=fun _ => MvPolynomial (Fin 2) k) 1 X

noncomputable def planeChart (k : Type) [Field k] :
    MvPolynomial (Fin 3) k →ₐ[k] RationalPlane k :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (RationalPlane k)).comp
    (aeval (chartVariables k))

theorem plane_general (k : Type) [Field k] : GeneralChart (planeChart k) := by
  intro n A hA hz
  have he : aeval (chartVariables k) A = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective _ (RationalPlane k))).mp hz
  let R := MvPolynomial (Fin 3) k
  let F := FractionRing R
  let j := IsScalarTower.toAlgHom k R F
  let z (i : Fin 3) := j (X i)
  have hn : z 0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (X_ne_zero _)
  let v (i : Fin 2) := z i.succ / z 0
  have hi : (fun i => z 0 * aeval v (chartVariables k i)) = z := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [chartVariables]
    simp [chartVariables,v,mul_div_cancel₀ _ hn]
  have ht := Motions.scale_form hA (fun i => aeval v (chartVariables k i)) (z 0)
  rw [hi,← comp_aeval_apply (chartVariables k) (aeval v),he,map_zero,mul_zero] at ht
  have hf : aeval z A = j A := by
    change aeval (fun i => j (X i)) A = j A
    rw [← comp_aeval_apply,aeval_X_left_apply]
  rw [hf] at ht
  exact (map_eq_zero_iff _ (IsFractionRing.injective R F)).mp ht

end Septic.QuarticMotion
