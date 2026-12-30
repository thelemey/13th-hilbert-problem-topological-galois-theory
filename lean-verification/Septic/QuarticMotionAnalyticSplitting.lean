import Septic.QuarticMotionFormalSheets
import Septic.QuarticMotionFractionSplits
import Septic.QuarticMotionPowerFraction

/-! Записка 62. §9. Конечное накрытие с локальными голоморфными выражениями и расщепление в поле рядов. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R S L M : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Field L] [Field M] [Algebra R S] [Algebra R L] [Algebra L M]
    [Algebra R M] [Algebra S M] [IsScalarTower R L M] [IsScalarTower R S M]
    [IsFractionRing R L] [IsFractionRing S M]
    [FiniteDimensional L M] [Algebra.IsSeparable L M]
variable {Y : Type} [TopologicalSpace Y] {p : Y → punctured}
    {a : R →+* boundedAlgebra} {b : Y → S →+* ℂ}

theorem Above.splits (h : Above p a b) (hi : ∀ x : S, IsIntegral R x)
    (hl : ∀ x : S, LocalExpression p (fun y => b y x))
    (hsep : ∀ y y', p y = p y' → (∀ x, b y x = b y' x) → y = y')
    (hp : IsCoveringMap p) (hfin : ∀ z, Finite {y : Y // p y = z})
    (hd : ∀ z, Module.finrank L M ≤ Nat.card {y : Y // p y = z})
    (z : punctured) (ι : L →+* LocalFrac ℂ)
    (hι : ∀ r : R, ι (algebraMap R L r) = intoLocal ℂ (taylorMap z (a r))) :
    ∃ (m : ℕ) (hm : 0 < m), ∀ x : M,
      (minpoly L x).Splits ((ramified ℂ hm).comp ι) := by
  obtain ⟨m,hm,φ,hin,hc⟩ := h.formal hi hl hsep hp hfin z
  let I := {y : Y // p y = diskPower hm z}
  letI : Finite I := hfin _
  let ψ : I → S →+* LocalFrac ℂ := fun i => (intoLocal ℂ).comp (φ i)
  have he (i : I) (r : R) :
      ψ i (algebraMap R S r) = ((ramified ℂ hm).comp ι) (algebraMap R L r) := by
    rw [RingHom.comp_apply,RingHom.comp_apply,hι,ramified_series,hc]
  have hj : Injective ψ := by
    intro i j hij
    apply hin
    apply RingHom.ext
    intro x
    apply IsFractionRing.injective (MvPowerSeries (Fin 3) ℂ) (LocalFrac ℂ)
    exact DFunLike.congr_fun hij x
  exact ⟨m,hm,fraction_splits _ ψ hi he hj (hd _)⟩

end Septic.QuarticMotion
