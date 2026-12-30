import Septic.QuarticMotionIdealRatio
import Septic.QuarticMotionProperSix
import Septic.QuarticMotionQuotientCenter

/-! Записка 62. §7. Следствие 6 в терминах локального кольца совместного центра. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}
open AlgebraicGeometry CategoryTheory
variable {E : IntermediateField k M} {Y : Scheme.{0}} {π : Y ⟶ Spec (.of k)}
    [IsIntegral Y] [IsProper π] [CharZero k] [CharZero M]

def NoJointValues {b : k →+* V} {g : Spec (.of V) ⟶ Y}
    (hb : ∀ a, (b a : M) = algebraMap k M a)
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)) (s : Fin 4 → M) (z : Fin 3 → M) :=
  let R := Y.presheaf.stalk (g.base (IsLocalRing.closedPoint V))
  letI := stalkScalars π (g.base (IsLocalRing.closedPoint V))
  let H := MvPolynomial.eval₂Hom (stalkEvaluation hb hg).toRingHom s
  ∀ L : Ideal (MvPolynomial (Fin 4) R), (∀ P ∈ L, H P = 0) →
    ∃ φ : (MvPolynomial (Fin 4) R ⧸ L) →+* V,
      (∀ P, (φ (Ideal.Quotient.mk L P) : M) = H P) ∧
      ¬ ∀ l, ∃ a : Localization.AtPrime (jointPrime φ), (evaluateJoint φ a : M) = z l

set_option maxHeartbeats 800000 in
theorem Limits.scheme_six (h : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p)
    (s : Setting E A B Z' X) (hU : U ∈ E) (hW : W ∈ E) (hZ : Z ∈ E)
    (hr : affRank k (values X (quartic U W Z)) 0 1 ≤ 2)
    (hi : i ≠ j) (ht : t i = t j) (hρ : Preserves D V ρ)
    (hs : ∀ l, D (normed (values X (quartic U W Z)) 0 1 l) = 0)
    (hd : functionRank π ≤ 2) (η : Spec (.of E) ⟶ Y)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    ∃ (b : k →+* V) (hb : ∀ a, (b a : M) = algebraMap k M a)
      (g : Spec (.of V) ⟶ Y) (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)),
      Spec.map (CommRingCat.ofHom (algebraMap V M)) ≫ g =
        Spec.map (CommRingCat.ofHom (algebraMap E M)) ≫ η ∧
        NoJointValues hb hg ![A,B,Z',delta X] ![U,W,Z] := by
  obtain ⟨b,hb,g,hg,he,hn⟩ := h.proper_six s hU hW hZ hr hi ht hρ hs hd η hη
  letI : CharZero (Resid V) := residue_charZero ρ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ha,hb',hc,hδ,_⟩ :=
    h.contact s.labels hi ht hρ (s.outputs hU hW hZ).2 hs
  have hm (l : Fin 4) : ![A,B,Z',delta X] l ∈ V := by
    fin_cases l
    · exact reduces_mem ha.value
    · exact reduces_mem hb'.value
    · exact reduces_mem hc.value
    exact reduces_mem hδ.value
  letI := stalkScalars π (g.base (IsLocalRing.closedPoint V))
  refine ⟨b,hb,g,hg,he,?_⟩
  intro L hL
  exact no_joint_germs (z:=![U,W,Z]) (η:=stalkEvaluation hb hg) hn
    (stalk_integral hb hg) hm L hL

end Septic.QuarticMotion
