import Septic.CurveAction
import Septic.FiniteConstants
import Septic.ExternalCoordinate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 41, §3. Независимую от h координату можно выбрать
в самом поле поверхности. Переход к относительному алгебраическому
замыканию сохраняет независимость от h. -/
namespace Septic.Curve
open IntermediateField Module
open scoped IntermediateField

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem closure_dimension (k : Type) [Field k] {C E : Type} [Field C] [Field E]
    [Algebra k C] [Algebra k E] [Algebra C E] [IsScalarTower k C E] :
    Algebra.trdeg k (algebraicClosure C E) = Algebra.trdeg k C := by
  let D := algebraicClosure C E
  letI : FaithfulSMul C D :=
    (faithfulSMul_iff_algebraMap_injective C D).mpr (algebraMap C D).injective
  have he := trdeg_add_eq k C (A := D)
  rw [trdeg_eq_zero (R := C),add_zero] at he
  exact he.symm

theorem single_coordinate [IsAlgClosed k] (B : IntermediateField k E)
    (hb : Algebra.trdeg k B = 2) {h : E} (hh : Transcendental k h) :
    ∃ t ∈ B, Transcendental k t ∧ Transcendental k⟮t⟯ h := by
  let A := k⟮h⟯
  let D := (algebraicClosure A E).restrictScalars k
  have hd : Algebra.trdeg k D = 1 := (closure_dimension k (C := A) (E := E)).trans (trdeg_singleton hh)
  have hn : ¬B ≤ D := by
    intro hl
    have hc := trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
    rw [hb,hd] at hc
    norm_num at hc
  obtain ⟨t,ht,hn'⟩ := Set.not_subset.mp (show ¬(B : Set E) ⊆ D from hn)
  have he : Transcendental A t := fun ha => hn' (mem_algebraicClosure_iff.mpr ha)
  have h₀ : h ∉ (⊥ : IntermediateField k E) := by
    intro h₁
    obtain ⟨a,rfl⟩ := mem_bot.mp h₁
    exact hh (isAlgebraic_algebraMap a)
  have hi := pair_with_external (mem_adjoin_simple_self k h) h₀ he
  refine ⟨t,ht,hi.transcendental 0,?_⟩
  apply IntermediateField.transcendental_adjoin_iff.mpr
  have hd' := hi.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  rw [Set.image_singleton] at hd'
  exact hd'

theorem select_curve [CharZero k] [IsAlgClosed k] (hf : (⊤ : IntermediateField k E).FG)
    (B : IntermediateField k E) (hb : Algebra.trdeg k B = 2) (hr : algebraicClosure B E = ⊥)
    {h : E} (hh : Transcendental k h) :
    ∃ C : IntermediateField k E, C ≤ B ∧ Algebra.trdeg k C = 1 ∧
      algebraicClosure C E = ⊥ ∧ Transcendental C h ∧ HasAction C := by
  obtain ⟨t,ht,ht',he⟩ := single_coordinate B hb hh
  let A := k⟮t⟯
  let D := algebraicClosure A E
  letI : FiniteDimensional A D := finite_constants (fg_over A hf)
  refine ⟨D.restrictScalars k,?_,(closure_dimension k (C := A) (E := E)).trans
    (trdeg_singleton ht'),algebraicClosure.algebraicClosure_eq_bot A E,?_,
    action_over_curve (C := D) ht'⟩
  · intro z hz
    have hl : A ≤ B := adjoin_simple_le_iff.mpr ht
    letI : Algebra A B := (inclusion hl).toAlgebra
    letI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hz' : IsAlgebraic A z := mem_algebraicClosure_iff.mp hz
    have hm := mem_algebraicClosure_iff.mpr (hz'.tower_top B)
    rw [hr] at hm
    obtain ⟨u,rfl⟩ := mem_bot.mp hm
    exact u.property
  · intro ha
    exact he ((show IsAlgebraic D h from ha).isIntegral.trans_isAlgebraic A)

end Septic.Curve
