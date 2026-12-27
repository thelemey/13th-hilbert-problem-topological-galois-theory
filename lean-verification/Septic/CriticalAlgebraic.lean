import Septic.FixedPointsVelocity

/-! Записка 44, §9. Конечность общего слоя по паре критических
точек в терминах алгебраичности над полем значений двойных отношений. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [CharZero Ω] {A : IntermediateField F Ω} {B : IntermediateField k Ω}
    {x : Label → Ω} {p q : Ω}

theorem critical_algebraic (hx : Function.Injective x) (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q)
    (hi : Function.Injective (criticalImage p q x))
    (hb : ∀ i, x i ∈ B) (hr : ∀ i, normalized (criticalImage p q x) i ∈ B) :
    IsAlgebraic B p ∧ IsAlgebraic B q := by
  have he (d : Derivation B Ω Ω) : d p = 0 ∧ d q = 0 := by
    apply fixed_points_velocity hx hm hp hq d
    · exact fun i => d.map_algebraMap (⟨x i,hb i⟩ : B)
    · apply velocity_of_normalized d hi
      exact fun i => d.map_algebraMap (⟨_,hr i⟩ : B)
  exact ⟨algebraic_of_all_derivations (fun d => (he d).1),
    algebraic_of_all_derivations (fun d => (he d).2)⟩

theorem critical_relative (hx : Function.Injective x) (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q)
    (hi : Function.Injective (criticalImage p q x)) :
    let D := crossField A (criticalImage p q x)
    IsAlgebraic D p ∧ IsAlgebraic D q := by
  intro D
  exact critical_algebraic hx hm hp hq hi
    (fun i => D.algebraMap_mem (⟨_,hm i⟩ : A))
    (fun i => subset_adjoin A _ (Set.mem_range_self i))

end Septic
