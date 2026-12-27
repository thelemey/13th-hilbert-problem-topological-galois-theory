import Septic.PencilOpen

/-! Записка 47, лемма 5. Одно непустое главное открытое множество
в пространстве четырнадцати коэффициентов многочлена P. -/
namespace Septic
open Filter IntermediateField
open scoped Ultra
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}
variable {N : Type} [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    [Algebra k E] [IsScalarTower k E M] {a b c : M} {x : Label → M}
open Diagram
open Polynomial

noncomputable def choicePolynomial (c : Fin 14 → k) : Polynomial k :=
  ((degreeLTEquiv k 14).symm c).val

omit [IsAlgClosed k] [CharZero k] in
theorem choice_degree (c : Fin 14 → k) : (choicePolynomial c).natDegree ≤ 13 := by
  by_cases he : choicePolynomial c = 0
  · simp [he]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr
    (mem_degreeLT.mp ((degreeLTEquiv k 14).symm c).property))

def GoodChoice (N : Type) [Field N] [Algebra M N] [Algebra k N] [IsScalarTower k M N]
    (π : A7 ≃* (M ≃ₐ[E] M)) (D : IntermediateField k M) (x t : Label → M) : Prop :=
  PermutesSeven π t ∧ Function.Injective t ∧ (∀ i, t i ∈ D) ∧
    crossRank k t = 1 ∧ HasPencil N D x t

theorem general_polynomial (N : Type) [Field N] [Algebra M N] [Algebra k N]
    [IsScalarTower k M N] [IsAlgClosed N] [Algebra.IsAlgebraic M N]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k M = 3) (hd : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (hn : Transcendental k u) (hδ : d u = 1)
    (π : A7 ≃* (M ≃ₐ[E] M)) (hw : PermutesSeven π w)
    (hin : Function.Injective w) (hm : ∀ i, w i ∈ D) :
    ∃ q : MvPolynomial (Fin 14) M, q ≠ 0 ∧
      ∀ c : Fin 14 → k, MvPolynomial.eval (algebraMap k M ∘ c) q ≠ 0 →
        GoodChoice N π D x (polynomialLabels (choicePolynomial c) w) := by
  obtain ⟨p,hp,h⟩ := CurveChoice.open_pencil N hi hx he hd hu hn π w d
  let f := p * distinctFactor M
  have hv (i) : d (w i) ≠ 0 := by
    intro he
    have hh := curve_killed D hd (hm i) (label_not_constant
      (realizes_constants π hw) hin i) d he u hu
    exact one_ne_zero (hδ.symm.trans hh)
  obtain ⟨q,hq⟩ := linear_substitution (sevenJets w (d ∘ w)) f
  obtain ⟨y,hy⟩ := open_linear k (sevenJets_bijective (v := d ∘ w) hin hv).2
    (mul_ne_zero hp (distinctFactor_ne M))
  have hq' : q ≠ 0 := fun hzero => hy ((hq (algebraMap k M ∘ y)).symm.trans
    (hzero.symm ▸ map_zero _))
  refine ⟨q,hq',?_⟩
  intro c hc
  let P := choicePolynomial c
  let t := polynomialLabels P w
  have hh : MvPolynomial.eval (curveJet d t) f ≠ 0 := by
    rw [hq,sevenJets_coefficients] at hc
    exact hc
  unfold f at hh
  rw [map_mul] at hh
  have ht := distinct_eval d (right_ne_zero_of_mul hh)
  have hg := hw.polynomialLabels π P
  have ha := polynomialLabels_mem hm P
  have hr := crossRank_curve (realizes_constants π hg) ht D hd ha
  let s : CurveChoice π D w u d := ⟨t,⟨P,choice_degree c,rfl⟩,hg,ht,ha,hr,
    fun δ i => curve_chain_rule hd hu hn hδ (ha i) δ⟩
  exact ⟨hg,ht,ha,hr,h s (left_ne_zero_of_mul hh)⟩

end Septic
