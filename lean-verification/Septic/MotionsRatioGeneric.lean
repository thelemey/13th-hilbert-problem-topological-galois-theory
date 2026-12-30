import Septic.MotionsRatioMotion
import Septic.MotionsRatioDelta
import Septic.MotionsDeltaProduct

/-! Записка 61. §8. На общем слое дискриминант рациональной подстановки ненулевой и неподвижный. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}
variable [Algebra k Ω] {δ : Derivation k Ω Ω}

theorem Family.ratio_generic [CharZero M] [IsAlgClosed Ω] (h : Family k n m f)
    (hz : Transcendental M z) (he : ExtendsDerivation D δ)
    (ht : δ (aeval z f / z^n) = 0) (hn : n.Prime) (hs : Distinct P Q)
    (hp : P.natDegree < n) (hq : Q.natDegree < n)
    (ho : flow D n f P * Q = P * flow D n f Q) :
    let u := (1-aeval z f / z^n)⁻¹
    ∃ b : Ω, δ b = 0 ∧ b ≠ 0 ∧ aeval u (deltaDen n f Q) ≠ 0 ∧
      aeval u (deltaNum n f P Q) = b * aeval u (deltaDen n f Q) := by
  intro u
  let t := aeval z f / z^n
  have ht' := (h.pencil_generic hz).1
  obtain ⟨x,hx⟩ := h.enumerate_pencil ht'
  have hg (i : Fin n) : Transcendental M (x i) ∧ aeval (x i) f / (x i)^n = t := by
    apply h.in_generic_fiber (h.first_transcendental hz)
    rw [← hx]
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
  have hi : Function.Injective x := by
    simpa only [aeval_X] using h.distinct_values hz (P:=X) (by simp) hx
  let y (i : Fin n) := aeval (x i) P / aeval (x i) Q
  have hy : Function.Injective y := by
    intro i j hij
    apply hi
    exact separate_by_pair (hg i).1 (hg j).1 (h.rational_joint (hg i).1 hn hs hp hq)
      ((hg i).2.trans (hg j).2.symm) hij
  refine ⟨squareDelta y,?_,?_,h.delta_fraction ht' hx (fun i => hs.denom (hg i).1) P⟩
  · rw [squareDelta_product]
    exact stationary_product fun i => h.fixed_ratio he (hg i).1 (by rw [(hg i).2];exact ht) ho
  exact pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hy)

end Septic.Motions
