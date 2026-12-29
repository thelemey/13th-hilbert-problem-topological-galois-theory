import Septic.ControlRank
import Septic.SepticIndependentMarks
import Septic.PointedStage

/-! Записка 49, предложение 3. При E=K уже можно получить три
регулярные диаграммы, независимые модули, ранг три правой семёрки,
движение сумм и независимость обеих семёрок на слое каждой пары. -/
namespace Septic.Control
open Diagram IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field M] [CharZero M] [IsAlgClosed M] [Algebra k M] {x : Label → M} {a b c : M}

def Example (k : Type) [Field k] [Algebra k M] {a b c : M} {x : Label → M}
    (hx : RootLabels a b c x) (t : Label → M) : Prop :=
  ConjugatePairs (orientedBase k a b c x) x t ∧ Function.Injective t ∧
  crossRank k t = 3 ∧ SimpleHessian t ∧
    ∃ (U W : Form M) (z : Row M) (h : Prepared k⟮a⟯ x t U W z),
      AlgebraicIndependent k (familyJ U W z) ∧ MovingSums k h.regular hx ∧
        IndependentMarks k h.regular hx

omit [IsAlgClosed k] in
set_option maxHeartbeats 650000 in
theorem marks (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) (P : Polynomial k)
    (hg : Good k a x (polynomialLabels P x)) (hr : crossRank k (polynomialLabels P x) = 3) :
    Example k hx (polynomialLabels P x) := by
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  let y := labelIn K x
  obtain ⟨_,hgalois,ρ,hρ⟩ := septic_group hi hx ht
  letI := oriented_stage_galois (x := x) hi ht le_rfl
  have h : FullStage L K := ⟨.refl,inf_eq_left.mpr (base_le L)⟩
  have he : L.val ∘ polynomialLabels P y = polynomialLabels P x := by
    funext i
    exact (Polynomial.aeval_algHom_apply (L.val.restrictScalars k) (y i) P).symm
  have hc : ConjugatePairs K x (polynomialLabels P x) := by
    rw [← he]
    exact conjugate_pairs ρ hρ (PermutesSeven.polynomialLabels ρ hρ P)
  obtain ⟨hin,hs,U,W,z,hp⟩ := hg
  obtain ⟨_,hj⟩ := hp.full
  exact ⟨hc,hin,hr,hs,U,W,z,hp,hj.independent,hp.all_sums hi hx hc ρ y hρ rfl h,
    hp.independent_marks hi hx ht hs (Or.inr hr) hc ρ y hρ rfl h⟩

theorem example_extra (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) {q : MvPolynomial (Label ⊕ Label) M} (hq : q ≠ 0) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧ Example k hx (polynomialLabels P x) ∧
      MvPolynomial.eval (jet x P) q ≠ 0 := by
  obtain ⟨P,hP,hg,hr,hq⟩ := ranked_extra hi hx ht hq
  exact ⟨P,hP,marks hi hx ht P hg hr,hq⟩

theorem septic_control (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧ Example k hx (polynomialLabels P x) := by
  obtain ⟨P,hP,hg,_⟩ := example_extra hi hx ht (q := 1) one_ne_zero
  exact ⟨P,hP,hg⟩

end Septic.Control
