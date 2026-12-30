import Septic.QuarticMotionStageCenter
import Septic.QuarticMotionCorollarySix

/-! Записка 62. §7. Следствие 6 для собственного многообразия с точкой над E. -/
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

set_option maxHeartbeats 800000 in
theorem Limits.proper_six (h : Limits (ρ.comp (algebraMap k (constants D))) X U W Z t p)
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
        ¬ ∀ l, RegularAtCenter hb hg ![A,B,Z',delta X] (![U,W,Z] l) := by
  apply stage_center (s:=![A,B,Z',delta X]) (x:=![U,W,Z]) hd h.base _ η hη
  intro F hF
  exact h.corollary_six s hU hW hZ hr hi ht hρ hs hF

end Septic.QuarticMotion
