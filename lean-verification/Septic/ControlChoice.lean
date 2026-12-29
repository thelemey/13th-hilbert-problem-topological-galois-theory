import Septic.ControlPencil
import Septic.SimpleChoice

/-! Записка 49, предложение 3. Открытое условие для tᵢ=P(xᵢ).
Здесь нет предположения о башне либо о сжатии. Допускается добавить
любое ненулевое полиномиальное условие на первые струи. -/
namespace Septic.Control
open Diagram Polynomial IntermediateField Filter
open scoped Ultra IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M} {a b c : M}

noncomputable def jet (x : Label → M) (P : k[X]) : Label ⊕ Label → M :=
  Sum.elim (polynomialLabels P x) (polynomialLabels (derivative P) x)

theorem jet_coeff (x : Label → M) (c : Fin 14 → k) :
    sevenJets x (fun _ => 1) (algebraMap k M ∘ c) = jet x (choicePolynomial c) := by
  funext j
  cases j <;> simp only [sevenJets,LinearMap.coe_mk,AddHom.coe_mk,extend_coefficients,
    derivative_map,eval_map,jet,polynomialLabels,Sum.elim_inl,Sum.elim_inr,
    choicePolynomial,mul_one] <;> rfl

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M]

def Good (k : Type) [Field k] [Algebra k M] (a : M) (x t : Label → M) : Prop :=
  Function.Injective t ∧ SimpleHessian t ∧ ∃ U W z, Prepared k⟮a⟯ x t U W z

theorem good_open (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) :
    ∃ p : MvPolynomial (Label ⊕ Label) M, p ≠ 0 ∧
      ∀ P : k[X], MvPolynomial.eval (jet x P) p ≠ 0 → Good k a x (polynomialLabels P x) := by
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  let t (P : k[X]) := polynomialLabels P x
  let v (P : k[X]) := polynomialLabels (derivative P) x
  apply ultra_open (jet x) (fun P : k[X] => Good k a x (t P))
  intro L hL
  have he : ultraTuple L (jet x) = Sum.elim (ultraTuple L t) (ultraTuple L v) := by
    funext j; cases j <;> rfl
  rw [he] at hL
  have hu : AlgebraicIndependent M (ultraTuple L t) :=
    hL.comp (Sum.inl : Label → Label ⊕ Label) Sum.inl_injective
  have hm (P : k[X]) i l : d i (t P l) = v P l * d i (x l) := by
    simp only [t,v,polynomialLabels,Derivation.map_aeval,smul_eq_mul]
  have hs := independent_specialization hi hx ht
    (show Transcendental k a from hi.transcendental 0) hL d (fun i j => hd j i) hm
  exact (large_injective hu.injective).and
    ((HessianFamily.large_hessian t (independent_hessian hu)).and hs)

theorem good_extra (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) {q : MvPolynomial (Label ⊕ Label) M} (hq : q ≠ 0) :
    ∃ P : k[X], P.natDegree ≤ 13 ∧ Good k a x (polynomialLabels P x) ∧
      MvPolynomial.eval (jet x P) q ≠ 0 := by
  obtain ⟨p,hp,hh⟩ := good_open hi hx ht
  obtain ⟨s,hs⟩ := open_linear k (sevenJets_bijective (v := fun _ => 1) hx.inj
    fun _ => one_ne_zero).2 (mul_ne_zero hp hq)
  rw [jet_coeff,map_mul] at hs
  exact ⟨_,choice_degree s,hh _ (left_ne_zero_of_mul hs),right_ne_zero_of_mul hs⟩

end Septic.Control
