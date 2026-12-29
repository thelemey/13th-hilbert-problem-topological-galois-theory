import Septic.PreparedIndependent
import Septic.BothAxes

/-! Записка 49, §6. В каждом из двух эллиптических факторов
семь точек независимы над ℤ по модулю постоянных. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {K E D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

def IndependentMarks (k : Type) [Field k] [Algebra k M] {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l n : Fin 3, i ≠ l → (n = i ∨ n = l) →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let Q := centered U W z n
    let V := model (familyJ U W z n)
    letI := h.centered_elliptic n
    ∃ _ : V.IsElliptic, (∃ C : VariableChange M, C • pointed Q = V) ∧
      ∀ (C : VariableChange M) (hc : C • pointed Q = V),
        let P := fun m => changeEquiv hc (h.points hx n m)
        (∃ m, Cubic.Moves F (P m-P 0)) ∧ Cubic.Independent F P

set_option maxHeartbeats 650000 in
theorem Prepared.independent_marks (h : Prepared D x t U W z)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hm : Algebra.trdeg k M = 3) (hs : SimpleHessian t)
    (ht : ((∀ m, t m ∈ D) ∧ crossRank k t ≠ 0) ∨ crossRank k t = 3)
    (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E) : IndependentMarks k h.regular hx := by
  intro i l n hil hn F Q V
  letI := h.regular.centered_elliptic n
  obtain ⟨_,hV,he,_⟩ := h.all_sums hi hx hc ρ y hρ hy s i l n hil hn
  letI : (model (familyJ U W z n)).IsElliptic := hV
  refine ⟨hV,he,?_⟩
  intro C hC P
  obtain ⟨ha,hb⟩ := h.regular.both_axes hx hc ρ y hρ hy s n
  have hp := ha.change hC
  have hq := hb.change hC
  exact ⟨h.difference hi hx hm hs ht i l n hil hn P hp hq,
    h.independent_of_shifts hi hx hm hs ht hc ρ y hρ hy s i l n hil hn C hC hp hq⟩

end Septic.Diagram
