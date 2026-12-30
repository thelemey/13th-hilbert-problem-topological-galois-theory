import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing

/-! Записка 62. §9. Продолжение ветви с целого расширения до поля дробей. -/
namespace Septic.QuarticMotion
open Function
open scoped Classical
variable {R S L M N : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Field L] [Field M] [Field N] [Algebra R S] [Algebra R L] [Algebra L M]
    [Algebra R M] [Algebra S M] [IsScalarTower R L M] [IsScalarTower R S M]
    [IsFractionRing R L] [IsFractionRing S M]

theorem branch_injective (ι : L →+* N) (ψ : S →+* N)
    (hi : ∀ x : S, IsIntegral R x)
    (hc : ∀ r : R, ψ (algebraMap R S r) = ι (algebraMap R L r)) :
    Injective ψ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨r,hr,y,hy⟩ := (hi x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  have he := hc r
  rw [hy,map_mul,hx,zero_mul] at he
  apply hr
  apply IsFractionRing.injective R L
  apply ι.injective
  rw [map_zero,map_zero,he]

theorem fraction_branch (ι : L →+* N) (ψ : S →+* N)
    (hi : ∀ x : S, IsIntegral R x)
    (hc : ∀ r : R, ψ (algebraMap R S r) = ι (algebraMap R L r)) :
    ∃ φ : M →+* N, (∀ s : S, φ (algebraMap S M s) = ψ s) ∧
      ∀ a : L, φ (algebraMap L M a) = ι a := by
  let φ : M →+* N := IsFractionRing.lift (branch_injective ι ψ hi hc)
  have he (s : S) : φ (algebraMap S M s) = ψ s :=
    IsFractionRing.lift_algebraMap _ _
  have hh : φ.comp (algebraMap L M) = ι := by
    apply IsFractionRing.ringHom_ext (A:=R)
    intro r
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply R L M,
      IsScalarTower.algebraMap_apply R S M,he,hc]
  exact ⟨φ,he,fun a => DFunLike.congr_fun hh a⟩

end Septic.QuarticMotion
