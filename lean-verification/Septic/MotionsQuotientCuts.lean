import Septic.MotionsQuotientPlane

/-! Записка 61. §6. Непустота и конечность прообраза общих гиперплоскостей на плоскости произвольного положения. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}

def PlaneCut (U : Fin (d+1) → Fin n → L) (A : Fin d × T → M)
    (v : Fin (d+1) → M) : Prop :=
  ∀ j, ∑ p : T, A (j,p) * orbitValues T (combination U v) p = 0

theorem planeCut_iff (v : Fin (d+1) → M) :
    PlaneCut U A v ↔ LinearCuts (planeForms U T) A v := by
  simp only [PlaneCut,LinearCuts,planeForms_eval]

theorem QuotientModel.plane_cut [Infinite k] [IsAlgClosed M] (h : QuotientModel G i e T B)
    (hu : IndependentClasses U) (hi : AlgebraicIndependent L A) :
    let S := {z : Fin d → M | PlaneCut U A (Fin.cons 1 z)}
    S.Nonempty ∧ S.Finite ∧
      (∀ v : Fin (d+1) → M, v ≠ 0 → PlaneCut U A v →
        v 0 ≠ 0 ∧ ∃ z ∈ S, ∀ l, v l = v 0 * (Fin.cons 1 z : Fin (d+1) → M) l) ∧
      ∀ z ∈ S, AlgebraicIndependent L z ∧
        FiniteDimensional (cutBase L A) (cutPoint L A z) := by
  simp only [planeCut_iff]
  obtain ⟨hn,hf,hs⟩ := finite_linear_cuts (h.plane_free hu) (h.plane_degree U)
    (Nat.mul_pos Fintype.card_pos h.pos) hi
  refine ⟨hn,hf,hs,?_⟩
  intro z hz
  obtain ⟨hc,p,hp⟩ := (normalized_cuts (h.plane_free hu)).mpr hz
  exact ⟨hc.independent hp hi,hc.finite hp hi⟩

end Septic.Motions
