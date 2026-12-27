import Septic.CurveFreedom
import Septic.GenericUltra

/-! Записка 47. Семь значений и семь производных независимы
в одной ультрастепени. В каждой компоненте действует правило цепочки,
метки имеют ранг один и принадлежат исходной кривой. -/
namespace Septic
open Filter IntermediateField
open scoped Ultra
variable {k M E : Type} [Field k] [Field M] [Field E] [Algebra k M] [Algebra E M]
    {D : IntermediateField k M} {π : A7 ≃* (M ≃ₐ[E] M)} {w : Label → M} {u : M}
    {d : Derivation k M M}

structure CurveChoice (π : A7 ≃* (M ≃ₐ[E] M)) (D : IntermediateField k M)
    (w : Label → M) (u : M) (d : Derivation k M M) where
  t : Label → M
  polynomial : ∃ P : Polynomial k, P.natDegree ≤ 13 ∧ t = polynomialLabels P w
  action : PermutesSeven π t
  distinct : Function.Injective t
  curve : ∀ i, t i ∈ D
  rank : crossRank k t = 1
  chain : ∀ (δ : Derivation k M M) i, δ (t i) = d (t i) * δ u

namespace CurveChoice

variable (U : Ultrafilter (CurveChoice π D w u d))

def values (i : Label) := germMap U M (fun s => s.t i)

def speeds (i : Label) := germMap U M (fun s => d (s.t i))

theorem chain_rule (δ : Derivation k M M) (i : Label) :
    Ultra.derivative U δ (values U i) =
      speeds U i * algebraMap M (Ultra U M) (δ u) := by
  exact (large_eq (fun s : CurveChoice π D w u d => δ (s.t i))
    (fun s => d (s.t i) * δ u)).mpr (Eventually.of_forall fun s => s.chain δ i)

end CurveChoice

theorem CurveFreedom.independent (h : CurveFreedom k π D) :
    ∃ (w : Label → M) (u : M) (d : Derivation k M M)
      (U : Ultrafilter (CurveChoice π D w u d)),
      PermutesSeven π w ∧ Function.Injective w ∧ (∀ i, w i ∈ D) ∧
      u ∈ D ∧ Transcendental k u ∧ (∀ g, π g u = u) ∧ d u = 1 ∧
      AlgebraicIndependent M (Sum.elim (CurveChoice.values U) (CurveChoice.speeds U)) := by
  obtain ⟨w,u,d,hw,hi,hm,hu,hn,hg,hd,hf⟩ := h
  let x (s : CurveChoice π D w u d) := curveJet d s.t
  have hh : ∃ U, AlgebraicIndependent M (ultraTuple U x) := by
    apply generic_ultra
    intro J _ F hF
    obtain ⟨P,t,hP,ht,hπ,hi',hm',hr,hf',hc⟩ := hf J F hF
    exact ⟨⟨t,⟨P,hP,ht⟩,hπ,hi',hm',hr,hc⟩,hf'⟩
  obtain ⟨U,hU⟩ := hh
  refine ⟨w,u,d,U,hw,hi,hm,hu,hn,hg,hd,?_⟩
  have he : Sum.elim (CurveChoice.values U) (CurveChoice.speeds U) = ultraTuple U x := by
    funext l; cases l <;> rfl
  rwa [he]

end Septic
