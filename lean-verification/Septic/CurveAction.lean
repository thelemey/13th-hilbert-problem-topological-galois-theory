import Septic.SymmetricCurve
import Septic.CurveBaseChange
import Mathlib.Data.Nat.Prime.Infinite

/-! Над любым конечным расширением рационального поля одной
переменной есть конечное расширение с точным действием A₇.
Порядок простого числа выбирается после поля базы. -/
namespace Septic.Curve
open IntermediateField Module
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

def HasAction (E : Type) [Field E] : Prop :=
  ∃ (D : Type) (_ : Field D) (_ : Algebra E D), FiniteDimensional E D ∧
    ∃ β : A7 →* (D ≃ₐ[E] D), Function.Injective β

variable {k C F : Type} [Field k] [Field C] [Field F] [Algebra k C] [Algebra k F]

theorem rational_equiv {x : C} {y : F} (hx : Transcendental k x) (hy : Transcendental k y) :
    Nonempty (k⟮x⟯ ≃ₐ[k] k⟮y⟯) := by
  let e := AlgEquiv.ofInjective (Polynomial.aeval x) (transcendental_iff_injective.mp hx)
  let f := Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k x).symm
  let u := AlgEquiv.ofInjective (Polynomial.aeval y) (transcendental_iff_injective.mp hy)
  let v := Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k y).symm
  exact ⟨IsFractionRing.algEquivOfAlgEquiv ((e.trans f).symm.trans (u.trans v))⟩

theorem finite_transport {K L : Type} [Field K] [Field L] [Algebra L C]
    [FiniteDimensional L C] (e : K ≃+* L) :
    ∃ _ : Algebra K C, FiniteDimensional K C := by
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : FiniteDimensional K L := RingHom.Finite.of_surjective e.toRingHom e.surjective
  letI : Algebra K C := ((algebraMap L C).comp e.toRingHom).toAlgebra
  letI : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨inferInstance,FiniteDimensional.trans K L C⟩

variable [CharZero k] [IsAlgClosed k]

theorem action_over_line (k C : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field C] [Algebra (line k) C] [FiniteDimensional (line k) C] : HasAction C := by
  let d := finrank (line k) C
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (d.factorial + 7)
  let m := p-2
  have he : m+2 = p := by unfold m; omega
  obtain ⟨L,_,_,_,_,⟨α⟩⟩ := symmetric_extension k (m := m) (by omega) (by rwa [he])
  apply large_base_change C α
  · rw [slots_card]; omega
  · rw [slots_card]
    change d.factorial + 1 < m+2
    omega

omit [Algebra k C] in
theorem action_over_curve {x : F} (hx : Transcendental k x)
    [Algebra k⟮x⟯ C] [FiniteDimensional k⟮x⟯ C] : HasAction C := by
  obtain ⟨e⟩ := rational_equiv (parameter_transcendental k (SeriesField k)) hx
  obtain ⟨a,h⟩ := finite_transport (C := C) e.toRingEquiv
  exact action_over_line k C

end Septic.Curve
