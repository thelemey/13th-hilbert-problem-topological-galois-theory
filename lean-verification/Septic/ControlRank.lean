import Septic.ControlChoice
import Septic.CrossJacobian

/-! Записка 49, предложение 3. Определитель для ранга правой
семёрки ненулевой при P=X. Условие совместимо с любым непустым
главным открытым условием на значения и производные. -/
namespace Septic.Control
open Diagram MvPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M} {a b c : M}

noncomputable def test (x : Label → M) (d : Fin 3 → Derivation k M M) :
    MvPolynomial (Label ⊕ Label) M :=
  determinant (rows (fun i => X (.inl i))
    (fun j i => X (.inr i)*C (d j (x i))))

theorem test_eval (x : Label → M) (d : Fin 3 → Derivation k M M) (P : Polynomial k) :
    eval (jet x P) (test x d) =
      determinant (rows (polynomialLabels P x) (fun j => d j ∘ polynomialLabels P x)) := by
  rw [test,← determinant_map]
  apply congrArg determinant
  funext i j
  simp only [mapForm,rows,rate,diff,den,numerator,map_mul,map_sub,map_add,eval_X,eval_C,
    jet,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,polynomialLabels,
    Derivation.map_aeval,smul_eq_mul]

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M]

omit [CharZero k] [IsAlgClosed k] [IsAlgClosed M] in
theorem test_nonzero (hi : Function.Injective x) (h : theta k x ≠ 0) :
    ∃ d : Fin 3 → Derivation k M M, test x d ≠ 0 := by
  obtain ⟨d,hd⟩ := witness hi h
  refine ⟨d,fun he => hd ?_⟩
  have hh : polynomialLabels (Polynomial.X : Polynomial k) x = x :=
    funext fun _ => Polynomial.aeval_X _
  have hz := test_eval x d (Polynomial.X : Polynomial k)
  rw [he,map_zero,hh] at hz
  exact hz.symm

theorem ranked_extra (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) {q : MvPolynomial (Label ⊕ Label) M} (hq : q ≠ 0) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧ Good k a x (polynomialLabels P x) ∧
      crossRank k (polynomialLabels P x) = 3 ∧ eval (jet x P) q ≠ 0 := by
  obtain ⟨d,hd⟩ := test_nonzero hx.inj (septic_theta_ne hi hx ht)
  obtain ⟨P,hP,hg,he⟩ := good_extra hi hx ht (mul_ne_zero hd hq)
  rw [map_mul,test_eval] at he
  exact ⟨P,hP,hg,ranking hg.1 ht (left_ne_zero_of_mul he),right_ne_zero_of_mul he⟩

end Septic.Control
