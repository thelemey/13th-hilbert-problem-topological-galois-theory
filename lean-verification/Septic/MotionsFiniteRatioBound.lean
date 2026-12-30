import Septic.MotionsFiniteRatioKernel

/-! Записка 61. §8. Спуск с алгебраического замыкания и подсчёт ранга в координатах без полюсов на критических слоях. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {d : ℕ} {i j l : Fin n}

theorem Family.finite_ratio_bound [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hn : n.Prime) (hs : Distinct P Q) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : d < n)
    (hfin : ∀ a ∈ fibers n (f.map (algebraMap M (AlgebraicClosure M))), aeval a Q ≠ 0) :
    min m (n-1-2*d) ≤ rank k (ratio x P Q) := by
  apply And.left (b:=rank k (ratio x P Q) ≤ m)
  apply h.estimate (d:=2*d) (rationalMotion k f x P Q)
  · exact fun E => h.rational_bound E.val hp hq
  · intro E
    apply h.rational_divides (D:=E.val) (P:=P) (Q:=Q) hi hx
    exact fun i => congrFun (LinearMap.mem_ker.mp E.property) i
  apply (injective_iff_map_eq_zero _).mpr
  intro E he
  apply Subtype.ext
  let A := AlgebraicClosure M
  obtain ⟨δ,hδ⟩ := extend_algebraic (M:=A) E.val
  have hh : flow E.val n f P * Q = P * flow E.val n f Q := sub_eq_zero.mp he
  have hz : δ = 0 := (h.lift (A:=A)).finite_ratio_kernel hn hs.lift
    (by rw [natDegree_map];exact hp.trans_lt hd) (by rw [natDegree_map];exact hq.trans_lt hd)
    (fun a ha => by rw [eval_map_algebraMap];exact hfin a ha) (by
      rw [lift_flow (D:=E.val) hδ,lift_flow (D:=E.val) hδ,← Polynomial.map_mul,
        ← Polynomial.map_mul,hh])
  change E.val = 0
  apply Derivation.ext
  intro a
  apply (algebraMap M A).injective
  rw [← hδ,hz,Derivation.zero_apply,Derivation.zero_apply,map_zero]

end Septic.Motions
