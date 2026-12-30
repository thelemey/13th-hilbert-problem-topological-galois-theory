import Septic.QuarticMotionCoverValues
import Septic.QuarticMotionPowerPull

/-! Записка 62. §9. Совместимое семейство гомоморфизмов из целого расширения в алгебру функций. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function Topology
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
  {m : ℕ} {hm : 0 < m} {i : Fin 3} {z : punctured} {w : ℂ}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {a : R →+* boundedAlgebra} {b : Y → S →+* ℂ}

theorem Above.sheet (h : Above p a b) (hi : ∀ x : S, IsIntegral R x)
    (hl : ∀ x : S, LocalExpression p (fun y => b y x)) (s : Sheets p (diskPower hm)) :
    ∃ φ : S →+* boundedAlgebra, (∀ z x, atPoint z (φ x) = b (s.val z) x) ∧
      ∀ r : R, φ (algebraMap R S r) = powerPull hm (a r) := by
  let φ : S →+* boundedAlgebra :=
    { toFun := fun x => ⟨fun z => b (s.val z) x,(hl x).pull s (h.bound (hi x))⟩
      map_zero' := bounded_ext fun z => map_zero (b (s.val z))
      map_one' := bounded_ext fun z => map_one (b (s.val z))
      map_add' := fun x x' => bounded_ext fun z => map_add (b (s.val z)) x x'
      map_mul' := fun x x' => bounded_ext fun z => map_mul (b (s.val z)) x x' }
  refine ⟨φ,fun _ _ => rfl,fun r => ?_⟩
  apply bounded_ext
  intro z
  change b (s.val z) (algebraMap R S r) = atPoint z (powerPull hm (a r))
  have hs : p (s.val z) = diskPower hm z := congrFun s.property z
  rw [h,hs,point_power]

end Septic.QuarticMotion
