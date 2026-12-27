import Septic.CenteredOrbit
import Septic.CurveShift
import Septic.CurveObstruction

/-! Записка 42, §8. Один элемент со следом нуль одновременно
для всех независимых пар. Формулировка начинается с поля кривой
на подходящем этапе. Достижимость этого этапа здесь не предполагается
следствием существования произвольной решающей башни. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {k E P : Type} [Field k] [Field E] [Field P]
    [Algebra k E] [Algebra k P] [Algebra E P] [IsScalarTower k E P]

def AllShifts (k E : Type) [Field k] [Field E] [Algebra k E] [Algebra k P] [Algebra E P]
    (y : Label → P) : Prop :=
  ∀ t h : E, AlgebraicIndependent k ![t,h] → ∀ u : Triple,
    wedge k ((fun i => algebraMap E P t * y i) ∘ u) = 0 ∧
    wedge k ((fun i => algebraMap E P t * y i + algebraMap E P h) ∘ u) ≠ 0

variable [CharZero k] [IsAlgClosed k] [CharZero E] [CharZero P] [Algebra.IsAlgebraic E P]

theorem all_shifts (he : Algebra.trdeg k E = 3)
    (D : IntermediateField k P) (hd : Algebra.trdeg k D = 1)
    {y : Label → P} (hy : ∀ i, y i ∈ D) (hi : Function.Injective y) (r : Realizes E y)
    (hj : Function.Injective (derivativeEval k E (y 0))) : AllShifts k E y := by
  intro t h hh u
  have ht : algebraMap E P t ≠ 0 := (map_ne_zero _).mpr (hh.ne_zero 0)
  have hp := trdeg_add_eq k E (A := P)
  rw [trdeg_eq_zero (R := E),add_zero,he] at hp
  have hr : Realizes k y := by
    intro g
    obtain ⟨σ,hσ⟩ := r g
    exact ⟨σ.restrictScalars k,hσ⟩
  have hs : Realizes k (fun i => algebraMap E P t * y i + algebraMap E P h) := by
    intro g
    obtain ⟨σ,hσ⟩ := r g
    refine ⟨σ.restrictScalars k,fun i => ?_⟩
    rw [AlgEquiv.restrictScalars_apply,map_add,map_mul,σ.commutes,σ.commutes,hσ]
  exact ⟨curve_scaled_zero D hd hy _ u,
    curve_shift_ne D hd hy hi hr ht hs (independent_pair_wedge hj he hh) hp.symm u⟩

variable {M F : Type} [Field M] [Field F] [Algebra k M] [Algebra k F]
    [Algebra E M] [Algebra E F] [Algebra M P] [Algebra F P]
    [IsScalarTower k E M] [IsScalarTower k E F] [IsScalarTower k F P]
    [IsScalarTower E M P] [IsScalarTower E F P] [CharZero F]
    [IsGalois E M] [IsGalois F P] [FiniteDimensional E M] [FiniteDimensional E F]
    [FiniteDimensional F P]

theorem common_witness (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    {A : IntermediateField E M} (ha : finrank E A = 7) (hbad : ¬HasBadDirection k A)
    (hn : ¬∀ z : M, algebraMap M (AlgebraicClosure P) z ∈ normalClosure E F (AlgebraicClosure P))
    (he : Algebra.trdeg k E = 3) {x : Label → P} (hτ : ∀ g i, τ g (x i) = x (g • i))
    (hx : Function.Injective x) (D : IntermediateField k P) (hd : Algebra.trdeg k D = 1)
    (hs : ∀ g : A7, ∀ z ∈ D, τ g z ∈ D)
    (hf : ∀ g : A7, (∀ z ∈ D, τ g z = z) → g = 1) :
    ∃ (z : F⟮x 0⟯) (y : Label → P), (z : P) = y 0 ∧ Algebra.trace F F⟮x 0⟯ z = 0 ∧
      y 0 ∉ (⊥ : IntermediateField F P) ∧ Function.Injective y ∧
      (∀ g i, τ g (y i) = y (g • i)) ∧ AllShifts k E y := by
  obtain ⟨z,y,hz,ht,ho,hi,hy,hg⟩ := centered_orbit τ hτ hx D hs hf
  have hne : y 0 ∉ (⊥ : IntermediateField k P) := by
    intro h
    obtain ⟨a,ha⟩ := mem_bot.mp h
    apply ho
    exact mem_bot.mpr ⟨algebraMap k F a,(IsScalarTower.algebraMap_apply k F P a).symm.trans ha⟩
  have hr : Realizes E y := fun g => ⟨(τ g).restrictScalars E,hg g⟩
  exact ⟨z,y,hz,ht,ho,hi,hg,all_shifts he D hd hy hi hr
    (curve_evaluation_injective ρ τ ha hbad hn D hd hf (hy 0) hne)⟩

end Septic
