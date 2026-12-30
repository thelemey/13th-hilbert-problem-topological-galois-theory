import Septic.MotionsRatioDelta
import Septic.MotionsCriticalDelta
import Septic.MotionsFiniteTargets

/-! Записка 61. §8. На критическом слое без полюсов числитель дискриминанта нулевой, а знаменатель ненулевой. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}

theorem Family.ratio_critical [CharZero M] [IsAlgClosed M] (h : Family k n m f)
    (hq : ∀ a ∈ fibers n f, eval a Q ≠ 0) {w : M} (hw : (critical n f).IsRoot w)
    (ht : target n f w ≠ 1) (P : M[X]) :
    eval (1 - target n f w)⁻¹ (deltaNum n f P Q) = 0 ∧
    eval (1 - target n f w)⁻¹ (deltaDen n f Q) ≠ 0 := by
  obtain ⟨x,hx⟩ := h.enumerate_pencil ht
  have hn : ¬ Function.Injective x := by
    intro hi
    have hh := Fintype.nodup_map_univ_iff_injective.mpr hi
    rw [hx,Multiset.nodup_iff_count_le_one] at hh
    have he := hh w
    rw [count_roots] at he
    exact (h.critical_multiple hw ht).not_ge he
  have hg (i : Fin n) : aeval (x i) Q ≠ 0 := by
    rw [coe_aeval_eq_eval]
    apply hq
    refine ⟨w,hw,?_⟩
    have he : x i ∈ (pencilPoly n f (target n f w)).roots := by
      rw [← hx]
      exact Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
    have hh := (mem_roots'.mp he).2
    rwa [IsRoot,pencil_eval,coe_aeval_eq_eval,sub_eq_zero] at hh
  obtain ⟨hd,he⟩ := h.delta_fraction ht hx hg P
  rw [coe_aeval_eq_eval] at hd he
  refine ⟨?_,hd⟩
  let y (a : M) := aeval a P / aeval a Q
  have hz : (Matrix.vandermonde (y ∘ x)).det = 0 := by
    by_contra ht'
    exact hn (fun i j hij => Matrix.det_vandermonde_ne_zero_iff.mp ht' (congrArg y hij))
  rw [he,squareDelta]
  apply mul_eq_zero_of_left
  change (Matrix.vandermonde (y ∘ x)).det^2 = 0
  rw [hz];norm_num

end Septic.Motions
