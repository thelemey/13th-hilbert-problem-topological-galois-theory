import Septic.QuarticMotionProperCenter

/-! Записка 62. §7. Точка над полем этапа E и предел после перехода к композиту M. -/
namespace Septic.QuarticMotion
open AlgebraicGeometry CategoryTheory
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {Z : Scheme.{0}} {π : Z ⟶ Spec (.of k)}
open IsLocalRing
variable {b : k →+* V} {g : Spec (.of V) ⟶ Z}
variable {I D : Type} {s : I → M} {x : D → M}
    {E : IntermediateField k M}

theorem change_point (η : Spec (.of E) ⟶ Z)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    (Spec.map (CommRingCat.ofHom (algebraMap E M)) ≫ η) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap k M)) := by
  rw [Category.assoc,hη,← Spec.map_comp]
  rfl

theorem stage_center [IsIntegral Z] [IsProper π] (hd : functionRank π ≤ 2)
    {r : k →+* Resid V} (hr : OverBase V r)
    (h : ∀ F : IntermediateField k M, Algebra.trdeg k F ≤ 2 →
      ¬ ∀ l, RegularMix V F s (x l))
    (η : Spec (.of E) ⟶ Z)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    ∃ (b : k →+* V) (hb : ∀ a, (b a : M) = algebraMap k M a)
      (g : Spec (.of V) ⟶ Z) (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)),
      Spec.map (CommRingCat.ofHom (algebraMap V M)) ≫ g =
        Spec.map (CommRingCat.ofHom (algebraMap E M)) ≫ η ∧
        ¬ ∀ l, RegularAtCenter hb hg s (x l) :=
  proper_center hd hr h _ (change_point η hη)

end Septic.QuarticMotion
