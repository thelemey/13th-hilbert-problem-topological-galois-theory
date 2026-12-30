import Septic.MotionsIncidenceFinite
import Septic.MotionsInvariantScaling
import Septic.CommonZero

/-! Записка 61. §6. Общие линейные комбинации форм на проективном пространстве и аффинные карты. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k M J : Type} [Field k] [Field M] [Algebra k M] [Fintype J] {d D : ℕ}
    {H : J → MvPolynomial (Fin (d+1)) k} {A : Fin d × J → M}
    {z : Fin d → M} {x : Fin (d+1) → M}

def LinearCuts (H : J → MvPolynomial (Fin (d+1)) k) (A : Fin d × J → M)
    (x : Fin (d+1) → M) : Prop :=
  ∀ i, ∑ q, A (i,q) * aeval x (H q) = 0

def BaseFree (M : Type) [Field M] [Algebra k M] (H : J → MvPolynomial (Fin (d+1)) k) : Prop :=
  ∀ x : Fin (d+1) → M, x ≠ 0 → ∃ q, aeval x (H q) ≠ 0

noncomputable def chartForms (H : J → MvPolynomial (Fin (d+1)) k) (a : k) (q : J) :
    MvPolynomial (Fin d) k :=
  aeval (Fin.cons (C a) X) (H q)

omit [Fintype J] in
theorem chartForms_eval (H : J → MvPolynomial (Fin (d+1)) k) (a : k) (z : Fin d → M) (q : J) :
    aeval z (chartForms H a q) = aeval (Fin.cons (algebraMap k M a) z) (H q) := by
  rw [chartForms,comp_aeval_apply]
  congr 2
  funext i
  cases i using Fin.cases <;> simp

theorem LinearCuts.chart (h : LinearCuts H A x) {a : k} (ha : x 0 = algebraMap k M a) :
    Incident (chartForms H a) A (Fin.tail x) := by
  intro i
  simp only [chartForms_eval,← ha,Fin.cons_self_tail]
  exact h i

theorem LinearCuts.scale (h : LinearCuts H A x) (hh : ∀ q, (H q).IsHomogeneous D) (c : M) :
    LinearCuts H A (fun l => c*x l) := by
  intro i
  have he (q : J) : A (i,q)*aeval (fun l => c*x l) (H q) =
      c^D * (A (i,q)*aeval x (H q)) := by rw [scale_form (hh q),mul_left_comm]
  simp only [he,← mul_sum,h i,mul_zero]

theorem LinearCuts.exists_point [IsAlgClosed M] (H : J → MvPolynomial (Fin (d+1)) k)
    (A : Fin d × J → M) (hh : ∀ q, (H q).IsHomogeneous D) (hd : 0 < D) :
    ∃ x : Fin (d+1) → M, x ≠ 0 ∧ LinearCuts H A x := by
  let Q (i : Fin d) : MvPolynomial (Fin (d+1)) M :=
    ∑ q, C (A (i,q)) * MvPolynomial.map (algebraMap k M) (H q)
  have he (i) (x : Fin (d+1) → M) :
      aeval x (Q i) = ∑ q, A (i,q) * aeval x (H q) := by
    simp [Q,aeval_map_algebraMap]
  have hz (q : J) : aeval (0 : Fin (d+1) → M) (H q) = 0 := by
    simpa [zero_pow hd.ne'] using scale_form (hh q) (0 : Fin (d+1) → M) 0
  obtain ⟨x,hx,h⟩ := common_zero Q (fun i => by simp [he,hz]) (Nat.lt_succ_self _)
  exact ⟨x,hx,fun i => (he i x).symm.trans (h i)⟩

end Septic.Motions
