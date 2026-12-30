import Septic.MotionsDiscriminant
import Septic.MotionsCritical

/-! Записка 61. §5. Критический слой имеет кратный корень. Любая полиномиальная подстановка сохраняет совпадение двух значений. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

namespace Family
variable [CharZero M] (h : Family k n m f) {w : M}
include h

theorem critical_multiple (hw : (critical n f).IsRoot w) (ht : target n f w ≠ 1) :
    1 < (pencilPoly n f (target n f w)).rootMultiplicity w := by
  have hn := ne_zero_of_natDegree_gt ((h.pos.trans h.lt).trans_eq (h.pencil_degree ht).1.symm)
  have hz := h.critical_ne hw
  have he : target n f w * w^n = eval w f := div_mul_cancel₀ _ (pow_ne_zero n hz)
  apply (one_lt_rootMultiplicity_iff_isRoot hn).mpr
  constructor
  · rw [IsRoot,pencil_eval,coe_aeval_eq_eval,he,sub_self]
  rw [IsRoot,pencilPoly,Algebra.algebraMap_self,Polynomial.map_id,derivative_sub,
    derivative_C_mul,derivative_X_pow,eval_sub,eval_mul,eval_C,eval_mul,eval_C,eval_pow,
    eval_X,sub_eq_zero]
  apply mul_left_cancel₀ hz
  have hu : w^n = w^(n-1)*w := by rw [← pow_succ,Nat.sub_add_cancel (h.pos.trans h.lt)]
  rw [critical_identity hw,← he,hu]
  ring

theorem critical_delta [IsAlgClosed M] (hw : (critical n f).IsRoot w)
    (ht : target n f w ≠ 1) (P : M[X]) :
    eval (1 - target n f w)⁻¹ (branchDelta n f P) = 0 := by
  obtain ⟨x,hx⟩ := h.enumerate_pencil ht
  have hn : ¬ Function.Injective x := by
    intro hi
    have hh := Fintype.nodup_map_univ_iff_injective.mpr hi
    rw [hx,Multiset.nodup_iff_count_le_one] at hh
    have he := hh w
    rw [count_roots] at he
    exact (h.critical_multiple hw ht).not_ge he
  have he := h.specialize_delta ht hx P
  rw [coe_aeval_eq_eval,squareDelta] at he
  rw [he]
  have hz : (Matrix.vandermonde (fun i => aeval (x i) P)).det = 0 := by
    by_contra hd
    exact hn (fun i j hij => Matrix.det_vandermonde_ne_zero_iff.mp hd
      (congrArg (fun a => aeval a P) hij))
  rw [hz,zero_pow (by decide : 2 ≠ 0)]

end Family

end Septic.Motions
