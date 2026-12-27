import Septic.InvariantCoordinate
import Septic.DistinctJets

/-! Записка 47, §3. Все реализации общих струй сохраняют
одномерную зависимость дифференциалов на кривой. -/
namespace Septic
open Polynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {w v : Label → M}
open IntermediateField
variable {E : Type} [Field E] [Algebra E M] [Algebra k E] [IsScalarTower k E M]
    {D : IntermediateField k M} {u : M}

theorem polynomialLabels_mem (hm : ∀ i, w i ∈ D) (P : k[X]) (i : Label) :
    polynomialLabels P w i ∈ D := by
  let a : D := ⟨w i,hm i⟩
  have he : polynomialLabels P w i = D.val (aeval a P) := aeval_algHom_apply D.val a P
  rw [he]
  exact (aeval a P).property

theorem PermutesSeven.polynomialLabels (π : A7 ≃* (M ≃ₐ[E] M))
    (hw : PermutesSeven π w) (P : k[X]) : PermutesSeven π (Septic.polynomialLabels P w) := by
  intro g i
  have he := aeval_algHom_apply ((π g).restrictScalars k) (w i) P
  change aeval (π g (w i)) P = π g (aeval (w i) P) at he
  rw [hw] at he
  exact he.symm

variable [CharZero k] [IsAlgClosed k]

theorem curve_chain_rule (ht : Algebra.trdeg k D = 1) (hu : u ∈ D) (hn : Transcendental k u)
    {d : Derivation k M M} (hd : d u = 1) {x : M} (hx : x ∈ D) (δ : Derivation k M M) :
    δ x = d x * δ u := by
  have ho : u ∉ (⊥ : IntermediateField k M) := by
    rintro h
    obtain ⟨a,rfl⟩ := mem_bot.mp h
    exact hn (isAlgebraic_algebraMap a)
  have he := curve_killed D ht hu ho (δ - δ u • d)
    (by rw [Derivation.sub_apply,Derivation.smul_apply,hd,smul_eq_mul,mul_one,sub_self]) x hx
  rwa [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,sub_eq_zero,mul_comm (δ u)] at he

theorem curve_jets (π : A7 ≃* (M ≃ₐ[E] M)) (hw : PermutesSeven π w)
    (hi : Function.Injective w) (ht : Algebra.trdeg k D = 1) (hm : ∀ i, w i ∈ D)
    (hu : u ∈ D) (hn : Transcendental k u) {d : Derivation k M M} (hd : d u = 1)
    {F : MvPolynomial (Label ⊕ Label) M} (hF : F ≠ 0) :
    ∃ (P : k[X]) (t : Label → M), P.natDegree ≤ 13 ∧ t = polynomialLabels P w ∧
      PermutesSeven π t ∧ Function.Injective t ∧ (∀ i, t i ∈ D) ∧ crossRank k t = 1 ∧
      MvPolynomial.eval (curveJet d t) F ≠ 0 ∧
      ∀ (δ : Derivation k M M) i, δ (t i) = d (t i) * δ u := by
  have hv (i) : d (w i) ≠ 0 := by
    intro he
    have hh := curve_killed D ht (hm i) (label_not_constant
      (realizes_constants π hw) hi i) d he u hu
    exact one_ne_zero (hd.symm.trans hh)
  obtain ⟨P,hP,hj,he⟩ := distinct_jets d hi hv hF
  have hp := hw.polynomialLabels π P
  have ha := polynomialLabels_mem hm P
  exact ⟨P,_,hP,rfl,hp,hj,ha,crossRank_curve (realizes_constants π hp) hj D ht ha,he,
    fun δ i => curve_chain_rule ht hu hn hd (ha i) δ⟩

end Septic
