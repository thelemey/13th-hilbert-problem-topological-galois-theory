import Septic.QuarticMotionProperLift

/-! Записка 62. §7. Константы в локальном кольце предельной точки. -/
namespace Septic.QuarticMotion
open AlgebraicGeometry CategoryTheory
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {Z : Scheme.{0}} {π : Z ⟶ Spec (.of k)}
open IsLocalRing
variable {b : k →+* V} {g : Spec (.of V) ⟶ Z}

noncomputable def localConstants (π : Z ⟶ Spec (.of k)) (z : Z) :
    CommRingCat.of k ⟶ Z.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ Z.presheaf.germ ⊤ z trivial

noncomputable abbrev stalkScalars (π : Z ⟶ Spec (.of k)) (z : Z) :=
  (localConstants π z).hom.toAlgebra

theorem global_evaluation (g : Spec (.of V) ⟶ Z) :
    Z.presheaf.germ ⊤ (g.base (closedPoint V)) trivial ≫ Scheme.stalkClosedPointTo g =
      g.appTop ≫ (Scheme.ΓSpecIso (.of V)).hom := by
  rw [Scheme.germ_stalkClosedPointTo]
  simp [Scheme.Hom.appTop]

omit [Algebra k M] in
theorem stalk_constants (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)) :
    localConstants π (g.base (closedPoint V)) ≫ Scheme.stalkClosedPointTo g =
      CommRingCat.ofHom b := by
  rw [localConstants,Category.assoc,Category.assoc,global_evaluation,
    ← Category.assoc π.appTop,← Scheme.comp_appTop,hg,Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

end Septic.QuarticMotion
