import Septic.QuarticMotionStalkConstants
import Septic.QuarticMotionPairRegular

/-! Записка 62. §7. Подстановка ростков через продолжение точки в кольцо нормирования. -/
namespace Septic.QuarticMotion
open AlgebraicGeometry CategoryTheory
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {Z : Scheme.{0}} {π : Z ⟶ Spec (.of k)}
open IsLocalRing
variable {b : k →+* V} {g : Spec (.of V) ⟶ Z}

noncomputable def stalkEvaluation (hb : ∀ a, (b a : M) = algebraMap k M a)
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)) :
    letI := stalkScalars π (g.base (closedPoint V))
    Z.presheaf.stalk (g.base (closedPoint V)) →ₐ[k] M := by
  letI := stalkScalars π (g.base (closedPoint V))
  refine ⟨V.subtype.comp (Scheme.stalkClosedPointTo g).hom,?_⟩
  intro a
  have he : (Scheme.stalkClosedPointTo g).hom
      ((localConstants π (g.base (closedPoint V))).hom a) = b a :=
    DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (stalk_constants hg)) a
  exact (congrArg V.subtype he).trans (hb a)

theorem stalk_integral (hb : ∀ a, (b a : M) = algebraMap k M a)
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)) :
    letI := stalkScalars π (g.base (closedPoint V))
    ∀ a, stalkEvaluation hb hg a ∈ V := by
  intro a
  exact ((Scheme.stalkClosedPointTo g).hom a).property

def RegularAtCenter {I : Type} (hb : ∀ a, (b a : M) = algebraMap k M a)
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)) (s : I → M) (x : M) :=
  letI := stalkScalars π (g.base (closedPoint V))
  PairRegular V (stalkEvaluation hb hg) s x

end Septic.QuarticMotion
