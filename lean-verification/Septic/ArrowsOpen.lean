import Septic.ControlSpecialization
import Septic.ControlMarks

/-! Записка 49, предложение 3. Одно главное открытое условие
на струи сразу для всех трёх рангов. -/
namespace Septic.Control
open Diagram Polynomial IntermediateField Filter
open scoped Ultra IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M} {a b c : M}

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M]

def WithArrows (k : Type) [Field k] [Algebra k M] (a : M) (x t : Label → M) : Prop :=
  Function.Injective t ∧ SimpleHessian t ∧ ∃ U W z, Prepared k⟮a⟯ x t U W z ∧ Arrows k x t U W z

theorem arrows_open (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) :
    ∃ p : MvPolynomial (Label ⊕ Label) M, p ≠ 0 ∧
      ∀ P : k[X], MvPolynomial.eval (jet x P) p ≠ 0 → WithArrows k a x (polynomialLabels P x) := by
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  let t (P : k[X]) := polynomialLabels P x
  let v (P : k[X]) := polynomialLabels (derivative P) x
  apply ultra_open (jet x) (fun P : k[X] => WithArrows k a x (t P))
  intro L hL
  have he : ultraTuple L (jet x) = Sum.elim (ultraTuple L t) (ultraTuple L v) := by
    funext j; cases j <;> rfl
  rw [he] at hL
  have hu : AlgebraicIndependent M (ultraTuple L t) :=
    hL.comp (Sum.inl : Label → Label ⊕ Label) Sum.inl_injective
  have hm (P : k[X]) i l : d i (t P l) = v P l * d i (x l) := by
    simp only [t,v,polynomialLabels,Derivation.map_aeval,smul_eq_mul]
  have hs := arrows_specialization hi hx ht
    (show Transcendental k a from hi.transcendental 0) hL d (fun i j => hd j i) hm
  exact (large_injective hu.injective).and
    ((HessianFamily.large_hessian t (independent_hessian hu)).and hs)

theorem ranked_arrows (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) {q : MvPolynomial (Label ⊕ Label) M} (hq : q ≠ 0) :
    ∃ P : k[X], P.natDegree ≤ 13 ∧ WithArrows k a x (polynomialLabels P x) ∧
      crossRank k (polynomialLabels P x) = 3 ∧ MvPolynomial.eval (jet x P) q ≠ 0 := by
  obtain ⟨p,hp,hh⟩ := arrows_open hi hx ht
  obtain ⟨P,hP,_,hr,he⟩ := ranked_extra hi hx ht (mul_ne_zero hp hq)
  rw [map_mul] at he
  exact ⟨P,hP,hh _ (left_ne_zero_of_mul he),hr,right_ne_zero_of_mul he⟩

end Septic.Control
