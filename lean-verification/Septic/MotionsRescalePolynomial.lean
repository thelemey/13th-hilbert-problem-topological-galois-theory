import Septic.MotionsCenterScale
import Septic.MotionsFromCurve

/-! Записка 61. §7. Реализация нормировки над новым этапом без изменения степени подстановки. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {i j : Label} {n : ℕ} {u : M}
variable {K E : IntermediateField k M} {L : IntermediateField K M}

theorem scale_polynomial {F : IntermediateField k M} (h : E ≤ F) (x : Label → M)
    (P : E[X]) (hm : meanSeven (labels x P) ∈ E) (hu : u ∈ F) (hn : u ≠ 0) :
    ∃ Q : F[X], Q.natDegree = P.natDegree ∧ labels x Q = scaled (labels x P) u := by
  let v : F := ⟨u,hu⟩
  let a : F := ⟨_,h hm⟩
  let R := P.map (inclusion h).toRingHom
  have he (l) : aeval (x l) R = labels x P l := by
    unfold R labels
    rw [aeval_def,eval₂_map]
    rfl
  have hv : v ≠ 0 := fun hh => hn (congrArg F.val hh)
  refine ⟨C v⁻¹ * (R-C a),?_,?_⟩
  · rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hv)),natDegree_sub_C]
    exact natDegree_map _
  funext l
  rw [labels,map_mul,aeval_C,map_inv₀,map_sub,he,aeval_C,scaled,centerSeven,
    div_eq_mul_inv,mul_comm]
  rfl

end Septic.Motions
