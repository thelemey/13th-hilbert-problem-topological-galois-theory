import Septic.SepticGroup
import Septic.SepticWedge
import Septic.TowerDirections
import Septic.SurfaceCriterion

/-! Записки 39 и 42. Одновременная специализация критериев к полиному
X⁷ + aX³ + bX² + cX + 1 с тремя независимыми коэффициентами. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]

def Criteria (K : IntermediateField k Ω) (L : IntermediateField K Ω)
    (y : Label → L) (i : Label) (u : Triple) : Prop :=
  (SolvableByTower K L ↔ ∃ B, Tower K B ∧ (y i : Ω) ∈ B) ∧
  (SolvableByTower K L ↔ ∃ B, Tower K B ∧ B ⊓ L.restrictScalars k = K ∧
    DependentTriple B y u) ∧
  (SolvableByTower K L ↔ ∃ B, Tower K B ∧ B ⊓ L.restrictScalars k = K ∧
    VanishingTriple B y u) ∧
  (SolvableByTower K L ↔ ∃ B, Tower K B ∧ B ⊓ L.restrictScalars k = K ∧
    BadStage L B (y i)) ∧
  (SolvableByTower K L ↔ ∃ B, Tower K B ∧ B ⊓ L.restrictScalars k = K ∧
    HasSurfaceFamily k B B⟮stageValue L B (y i)⟯)

theorem septic_criteria [IsAlgClosed Ω] {a b c : Ω} {x : Label → Ω}
    (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (i : Label) (u : Triple) :
    let K := orientedBase k a b c x
    Criteria K (septicField k a b c x) (labelIn K x) i u := by
  intro K
  let L := septicField k a b c x
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group h hx ht
  have hi : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  have hd := oriented_trdeg h ht x
  exact ⟨solvable_iff_one_label ρ y hρ hi i, tower_iff_polynomial ρ y hρ hi u,
    tower_iff_wedge ρ y hρ hi u, tower_iff_bad_stage ρ y hρ hi hd i,
    tower_iff_surface_family ρ y hρ hi hd (oriented_fg k a b c x) i⟩

end Septic
