import Septic.MotionsLinearCuts

/-! Записка 61. §6. Непустое конечное проективное сечение общей системой гиперплоскостей. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J] {d D : ℕ}
    {H : J → MvPolynomial (Fin (d+1)) k} {A : Fin d × J → M}
    {z : Fin d → M} {x : Fin (d+1) → M}

theorem LinearCuts.no_infinity (h : LinearCuts H A x) (hx : x ≠ 0)
    (hf : BaseFree M H) (hh : ∀ q, (H q).IsHomogeneous D)
    (hi : AlgebraicIndependent k A) : x 0 ≠ 0 := by
  intro hz
  obtain ⟨i,hn⟩ : ∃ i : Fin d, x i.succ ≠ 0 := by
    by_contra! h0
    apply hx
    funext l
    cases l using Fin.cases
    · exact hz
    exact h0 _
  let y (l) := (x i.succ)⁻¹*x l
  have he : y i.succ = 1 := inv_mul_cancel₀ hn
  obtain ⟨p,hp⟩ := hf y (fun h => one_ne_zero (he.symm.trans (congrFun h i.succ)))
  have hy : y 0 = algebraMap k M 0 := by simp [y,hz]
  have hc := (h.scale hh (x i.succ)⁻¹).chart (show y 0 = _ from hy)
  have hp' : aeval (Fin.tail y) (chartForms H 0 p) ≠ 0 := by
    rw [chartForms_eval,← hy,Fin.cons_self_tail]
    exact hp
  have ht : Transcendental k (y i.succ) := (hc.independent hp' hi).transcendental i
  exact ht (he.symm ▸ isAlgebraic_one)

theorem normalized_cuts (hf : BaseFree M H) :
    z ∈ cutSolutions (chartForms H 1) A ↔ LinearCuts H A (Fin.cons 1 z) := by
  have hn : (Fin.cons 1 z : Fin (d+1) → M) ≠ 0 := fun h =>
    one_ne_zero (show (1:M) = 0 by simpa using congrFun h 0)
  obtain ⟨p,hp⟩ := hf _ hn
  have he : ∃ q, aeval z (chartForms H 1 q) ≠ 0 := ⟨p,by rw [chartForms_eval,map_one];exact hp⟩
  simp only [cutSolutions,Set.mem_setOf_eq,he,and_true]
  simp only [Incident,chartForms_eval,map_one,LinearCuts]

theorem finite_linear_cuts [IsAlgClosed M] (hf : BaseFree M H)
    (hh : ∀ q, (H q).IsHomogeneous D) (hd : 0 < D) (hi : AlgebraicIndependent k A) :
    let S := {z : Fin d → M | LinearCuts H A (Fin.cons 1 z)}
    S.Nonempty ∧ S.Finite ∧
      ∀ x : Fin (d+1) → M, x ≠ 0 → LinearCuts H A x →
        x 0 ≠ 0 ∧ ∃ z ∈ S, ∀ l, x l = x 0 * (Fin.cons 1 z : Fin (d+1) → M) l := by
  intro S
  have hc (x : Fin (d+1) → M) (hx : x ≠ 0) (h : LinearCuts H A x) :
      x 0 ≠ 0 ∧ ∃ z ∈ S, ∀ l, x l = x 0 * (Fin.cons 1 z : Fin (d+1) → M) l := by
    have hn := h.no_infinity hx hf hh hi
    let y l := (x 0)⁻¹*x l
    have hy : y 0 = 1 := inv_mul_cancel₀ hn
    have he : Fin.cons 1 (Fin.tail y) = y := by rw [← hy,Fin.cons_self_tail]
    refine ⟨hn,Fin.tail y,?_,fun l => ?_⟩
    · change LinearCuts H A (Fin.cons 1 (Fin.tail y))
      rw [he]
      exact h.scale hh _
    rw [he]
    exact (mul_inv_cancel_left₀ hn _).symm
  obtain ⟨x,hx,h⟩ := LinearCuts.exists_point H A hh hd
  obtain ⟨z,hz,_⟩ := (hc x hx h).2
  exact ⟨⟨z,hz⟩,(finite_cut (chartForms H 1) hi).subset (fun _ hu =>
    (normalized_cuts hf).mpr hu),hc⟩

end Septic.Motions
