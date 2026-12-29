import Septic.NinetySectionTransport

/-! Записка 52. Продолжение диагонального автоморфизма с фиксацией всех констант общего сечения. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {F A P : Type} [Field F] [Field A] [Field P]
    [Algebra F A] [Algebra A P] [Algebra F P] [IsScalarTower F A P] {r q : A} {t : P}
variable {T Ω : Type} [Field T] [Field Ω]

theorem lift_diagonal [IsAlgClosed F] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra A T] [Algebra F T] [IsScalarTower F A T] [Algebra.IsAlgebraic A T]
    [Algebra F Ω] [Algebra P Ω] [Algebra A Ω]
    [IsScalarTower A P Ω] [IsScalarTower F P Ω]
    (j : T →ₐ[A] Ω) (hi : AlgebraicIndependent F ![r,q]) (ht : Transcendental A t)
    (γ : T ≃ₐ[F] T) (hr : γ (algebraMap A T r) = algebraMap A T r)
    (hq : γ (algebraMap A T q) = algebraMap A T q) :
    ∃ μ : Ω ≃+* Ω, (∀ a, μ (j a) = j (γ a)) ∧ ∀ b : P,
      IsAlgebraic (sectionField F t r q) b → μ (algebraMap P Ω b) = algebraMap P Ω b := by
  letI : Algebra T Ω := j.toAlgebra
  letI : IsScalarTower A T Ω := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  letI : IsScalarTower F T Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F P Ω,IsScalarTower.algebraMap_apply F A P,
      ← IsScalarTower.algebraMap_apply A P Ω,IsScalarTower.algebraMap_apply F A T,
      ← IsScalarTower.algebraMap_apply A T Ω]
  let i := IsScalarTower.toAlgHom F A T
  have hh : AlgebraicIndependent F ![i r,i q] := by
    rw [show ![i r,i q] = i ∘ ![r,q] by funext n; fin_cases n <;> rfl]
    exact hi.map' i.injective
  have ht' : Transcendental T (algebraMap P Ω t) :=
    ((transcendental_algebraMap_iff (R:=A) (algebraMap P Ω).injective).mpr ht).extendScalars T
  obtain ⟨μ,hμ,hc⟩ := lift_section hh ht' γ hr hq
  exact ⟨μ,hμ,fun _ hb => hc _ (section_transport (Z:=T) hb)⟩

end Septic.Ninety
