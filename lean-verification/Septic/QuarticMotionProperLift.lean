import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Stalk
import Septic.Reduction

/-! Записка 62. §7. Собственность даёт продолжение точки параметров на кольцо нормирования. -/
namespace Septic.QuarticMotion
open AlgebraicGeometry CategoryTheory
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {Z : Scheme.{0}} {π : Z ⟶ Spec (.of k)}

theorem proper_lift [IsProper π] (η : Spec (.of M) ⟶ Z)
    (b : k →+* V) (hb : ∀ a, (b a : M) = algebraMap k M a)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k M))) :
    ∃ g : Spec (.of V) ⟶ Z, Spec.map (CommRingCat.ofHom (algebraMap V M)) ≫ g = η ∧
      g ≫ π = Spec.map (CommRingCat.ofHom b) := by
  have he : CommRingCat.ofHom (algebraMap k M) =
      CommRingCat.ofHom b ≫ CommRingCat.ofHom (algebraMap V M) := by
    ext a
    exact (hb a).symm
  have hs : CommSq η (Spec.map (CommRingCat.ofHom (algebraMap V M))) π
      (Spec.map (CommRingCat.ofHom b)) := by
    constructor
    rw [hη,he,Spec.map_comp]
  let S : ValuativeCommSq π := ⟨V,M,η,Spec.map (CommRingCat.ofHom b),hs⟩
  have hp : UniversallyClosed π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hp
  haveI : hs.HasLift := hp.1 S
  exact ⟨hs.lift,hs.fac_left,hs.fac_right⟩

end Septic.QuarticMotion
