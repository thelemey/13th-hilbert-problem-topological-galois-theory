import Septic.MotionsInvariantMotion

/-! Записка 61. §6. Подъём перестановки корней на поле точки с фиксацией всех коэффициентов матрицы. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}

set_option maxHeartbeats 850000 in
theorem QuotientModel.power_motion [Infinite k] [Algebra k (cutPoint L A z)]
    [IsScalarTower k L (cutPoint L A z)] (h : QuotientModel G i e T B)
    (hi : Function.Injective x) (hd : d+1 < n) (ha : AlgebraicIndependent L A)
    (hz : PlaneCut (powerPlane d x) A (Fin.cons 1 z))
    (u : L ≃ₐ[k] L) {g : G} (hu : ∀ l, u (x l) = x (g.val l)) :
    let N := cutPoint L A z
    ∃ σ : N ≃ₐ[k] N,
      (∀ a : L, σ (algebraMap L N a) = algebraMap L N (u a)) ∧
      (∀ j, σ (cutCoords L A z j) = cutCoords L A z j) ∧
      σ ∘ cutMatrix L A z = cutMatrix L A z := by
  intro N
  obtain ⟨hc,p,hp⟩ := (normalized_cuts (h.plane_free (powerPlane_independent hi hd))).mpr
    ((planeCut_iff _).mp hz)
  obtain ⟨σ,hs,ht,hv⟩ := hc.free_motion hp ha u
  have hn : MvPolynomial.aeval (cutCoords L A z) (chartForms
      (planeForms (powerPlane d x) T) 1 p) ≠ 0 := by
    intro he
    have hh := MvPolynomial.comp_aeval_apply (cutCoords L A z) (N.restrictScalars L).val
      (chartForms (planeForms (powerPlane d x) T) 1 p)
    rw [he,map_zero] at hh
    exact hp hh.symm
  have hx (l : Fin n) : σ (algebraMap L N (x l)) = algebraMap L N (x (g.val l)) := by
    rw [hs,hu]
  exact ⟨σ,hs,ht,hc.internal.fix_matrix hn σ (h.invariant_motion (g:=g) hx ht) hv⟩

end Septic.Motions
