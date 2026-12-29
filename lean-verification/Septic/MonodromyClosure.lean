import Septic.MonodromySpace
import Septic.FixedPointsVelocity
import Septic.CanonicalDegree

/-! Записка 53. Два поля кривых с общей ненулевой рациональной формой имеют одинаковые относительные алгебраические замыкания. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}

abbrev closedImage (u : M →ₐ[k] X) :=
  (algebraicClosure u.fieldRange X).restrictScalars k

variable [CharZero k] [CharZero M] [CharZero X]
    (h : CurveField k M) (hd : d s ≠ 0)
include h hd

omit [CharZero X] in
theorem kills_other (hb : b ≠ 0) (he : pull d u s a = pull d v s b)
    (δ : Derivation k X X) (hu : ∀ t, δ (u t) = 0) (t : M) : δ (v t) = 0 := by
  by_cases ht : IsAlgebraic k t
  · exact zero_on_algebraic δ (ht.algHom v)
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  have ht' := h.derivative_ne hd' (show Transcendental k t from ht)
  rw [pull_change h u hd ht',pull_change h v hd ht',pull,pull] at he
  have hh := congrArg δ.liftKaehlerDifferential he
  rw [map_smul,map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,hu,smul_zero,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left
    ((map_ne_zero_iff v v.injective).mpr (div_ne_zero hb ht'))

theorem closed_le (hb : b ≠ 0) (he : pull d u s a = pull d v s b) :
    closedImage v ≤ closedImage u := by
  intro x hx
  have hx' : IsAlgebraic v.fieldRange x := mem_algebraicClosure_iff.mp hx
  apply mem_algebraicClosure_iff.mpr
  apply algebraic_of_all_derivations
  intro δ
  let e := δ.restrictScalars k
  have hu (t : M) : e (u t) = 0 := δ.map_algebraMap (⟨u t,t,rfl⟩ : u.fieldRange)
  have hv : ∀ y ∈ v.fieldRange, e y = 0 := by
    rintro _ ⟨t,rfl⟩
    exact kills_other h hd hb he e hu t
  exact zero_on_algebraic (overConstants e v.fieldRange hv) hx'

theorem equal_closures (ha : a ≠ 0) (hb : b ≠ 0)
    (he : pull d u s a = pull d v s b) : closedImage u = closedImage v :=
  le_antisymm (closed_le h hd ha he.symm) (closed_le h hd hb he)

theorem disjoint_ranges (hn : closedImage u ≠ closedImage v) :
    Disjoint (LinearMap.range (forms d u s)) (LinearMap.range (forms d v s)) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,he⟩
  by_contra ha
  have ha' : a.val ≠ 0 := fun h => ha (by rw [show a = 0 from Subtype.ext h,map_zero])
  have hb' : b.val ≠ 0 := fun h => ha (by rw [← he,show b = 0 from Subtype.ext h,map_zero])
  exact hn (equal_closures h hd ha' hb' he.symm)

end Septic.Monodromy
