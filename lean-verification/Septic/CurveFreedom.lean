import Septic.CurveJets

/-! Записка 47, лемма 2. Порядок кванторов существенен. Поле,
параметр u и исходная орбита фиксированы до задания открытого
условия на четырнадцать переменных. -/
namespace Septic
open Polynomial Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {w v : Label → M}
open IntermediateField
variable {E : Type} [Field E] [Algebra E M] [Algebra k E] [IsScalarTower k E M]
    {D : IntermediateField k M} {u : M}

def CurveFreedom (k : Type) [Field k] [Algebra k M] (π : A7 ≃* (M ≃ₐ[E] M))
    (D : IntermediateField k M) : Prop :=
  ∃ (w : Label → M) (u : M) (d : Derivation k M M),
    PermutesSeven π w ∧ Function.Injective w ∧ (∀ i, w i ∈ D) ∧
    u ∈ D ∧ Transcendental k u ∧ (∀ g, π g u = u) ∧ d u = 1 ∧
    ∀ (ι : Type) [Fintype ι] (F : ι → MvPolynomial (Label ⊕ Label) M), (∀ i, F i ≠ 0) →
      ∃ (P : k[X]) (t : Label → M), P.natDegree ≤ 13 ∧ t = polynomialLabels P w ∧
        PermutesSeven π t ∧ Function.Injective t ∧ (∀ i, t i ∈ D) ∧ crossRank k t = 1 ∧
        (∀ i, MvPolynomial.eval (curveJet d t) (F i) ≠ 0) ∧
        ∀ (δ : Derivation k M M) i, δ (t i) = d (t i) * δ u

variable [CharZero k] [IsAlgClosed k] [CharZero M]

theorem curve_freedom (π : A7 ≃* (M ≃ₐ[E] M)) (hw : PermutesSeven π w)
    (hi : Function.Injective w) (ht : Algebra.trdeg k D = 1) (hm : ∀ i, w i ∈ D) :
    CurveFreedom k π D := by
  obtain ⟨u,hu,hn,hg,d,hd⟩ := invariant_coordinate π hw hi D hm
  refine ⟨w,u,d,hw,hi,hm,hu,hn,hg,hd,?_⟩
  intro ι _ F hF
  have he : ∏ i, F i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hF i)
  obtain ⟨P,t,hP,ht',hp,hj,ha,hr,hf,hc⟩ := curve_jets π hw hi ht hm hu hn hd he
  rw [map_prod] at hf
  exact ⟨P,t,hP,ht',hp,hj,ha,hr,fun i => prod_ne_zero_iff.mp hf i (mem_univ i),hc⟩

theorem curve_freedom_of_action [IsGalois E M] [FiniteDimensional E M] [CharZero E]
    (π : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M} (hπ : PermutesSeven π x)
    (hx : Function.Injective x) (ht : Algebra.trdeg k D = 1)
    (hs : ∀ g : A7, ∀ z ∈ D, π g z ∈ D)
    (hf : ∀ g : A7, (∀ z ∈ D, π g z = z) → g = 1) : CurveFreedom k π D := by
  obtain ⟨_,_,_,_,_,hi,hm,hw⟩ := centered_orbit π hπ hx D hs hf
  exact curve_freedom π hw hi ht hm

end Septic
