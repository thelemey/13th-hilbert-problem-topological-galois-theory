import Septic.QuarticMotionSheetValues
import Septic.QuarticMotionTaylorInjective

/-! Записка 62. §9. Различные точки слоя дают различные гомоморфизмы в формальное кольцо. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function Topology
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
  {m : ℕ} {hm : 0 < m} {i : Fin 3} {z : punctured} {w : ℂ}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {a : R →+* boundedAlgebra} {b : Y → S →+* ℂ}

theorem Above.formal (h : Above p a b) (hi : ∀ x : S, IsIntegral R x)
    (hl : ∀ x : S, LocalExpression p (fun y => b y x))
    (hsep : ∀ y y', p y = p y' → (∀ x, b y x = b y' x) → y = y')
    (hp : IsCoveringMap p) (hfin : ∀ z, Finite {y : Y // p y = z}) (z : punctured) :
    ∃ (m : ℕ) (hm : 0 < m)
      (φ : {y : Y // p y = diskPower hm z} → S →+* MvPowerSeries (Fin 3) ℂ),
      Injective φ ∧ ∀ y r, φ y (algebraMap R S r) = powerMap ℂ hm (taylorMap z (a r)) := by
  obtain ⟨m,hm,hs⟩ := power_lift hp hfin
  let I := {y : Y // p y = diskPower hm z}
  choose s he using fun y : I => hs z y.val y.property
  choose ψ heval hcomm using fun y : I => h.sheet hi hl (s y)
  let φ : I → S →+* MvPowerSeries (Fin 3) ℂ :=
    fun y => (taylorMap z).toRingHom.comp (ψ y)
  refine ⟨m,hm,φ,?_,?_⟩
  · intro y y' hy
    apply Subtype.ext
    apply hsep _ _ (y.property.trans y'.property.symm)
    intro x
    have e : taylorMap z (ψ y x) = taylorMap z (ψ y' x) := DFunLike.congr_fun hy x
    have e' := congrArg (atPoint z) (taylor_injective z e)
    rwa [heval,heval,he,he] at e'
  intro y r
  change taylorMap z (ψ y (algebraMap R S r)) = _
  rw [hcomm,taylor_substitution]

end Septic.QuarticMotion
