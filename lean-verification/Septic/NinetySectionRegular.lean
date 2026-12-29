import Septic.NinetySectionTransport
import Mathlib.FieldTheory.Galois.Infinite

/-! Записка 52. Регулярность после ввода свободного члена. Все автоморфизмы алгебраического замыкания продолжаются с фиксацией констант. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {F A P : Type} [Field F] [Field A] [Field P]
    [Algebra F A] [Algebra A P] [Algebra F P] [IsScalarTower F A P] {r q : A} {t : P}

theorem section_regular [IsAlgClosed F] [CharZero A] [CharZero P] {S : Set P}
    (hi : AlgebraicIndependent F ![r,q]) (ht : Transcendental A t)
    (gen : adjoin A S = ⊤) (hs : ∀ a ∈ S, IsAlgebraic (sectionField F t r q) a) :
    algebraicClosure A P = ⊥ := by
  let Ω := AlgebraicClosure P
  let Z := algebraicClosure A Ω
  letI : IsAlgClosure A Z := algebraicClosure.isAlgClosure A Ω
  letI : IsScalarTower F A Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F P Ω,IsScalarTower.algebraMap_apply F A P,
      IsScalarTower.algebraMap_apply A P Ω]
  letI : IsScalarTower F Z Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F A Ω,IsScalarTower.algebraMap_apply F A Z,
      IsScalarTower.algebraMap_apply A Z Ω]
  let i := IsScalarTower.toAlgHom F A Z
  have hh : AlgebraicIndependent F ![i r,i q] := by
    rw [show ![i r,i q] = i ∘ ![r,q] by funext n; fin_cases n <;> rfl]
    exact hi.map' i.injective
  have ht' : Transcendental Z (algebraMap P Ω t) :=
    ((transcendental_algebraMap_iff (R:=A) (algebraMap P Ω).injective).mpr ht).algebraicClosure
  apply eq_bot_iff.mpr
  intro x hx
  let j := IsScalarTower.toAlgHom A P Ω
  let y : Z := ⟨j x,(map_mem_algebraicClosure_iff j).mpr hx⟩
  have hfix (σ : Z ≃ₐ[A] Z) : σ y = y := by
    obtain ⟨μ,hμ,hc⟩ := lift_section hh ht' (σ.restrictScalars F) (σ.commutes r) (σ.commutes q)
    have ha (a : A) : μ (algebraMap P Ω (algebraMap A P a)) =
        algebraMap P Ω (algebraMap A P a) := by
      rw [← IsScalarTower.algebraMap_apply A P Ω,IsScalarTower.algebraMap_apply A Z Ω,hμ]
      exact congrArg (algebraMap Z Ω) (σ.commutes a)
    have hb (a : P) (h : a ∈ S) : μ (algebraMap P Ω a) = algebraMap P Ω a :=
      hc _ (section_transport (Z:=Z) (hs a h))
    have he := generated_fixed (μ.toRingHom.comp (algebraMap P Ω)) (algebraMap P Ω) gen ha hb x
    exact Subtype.ext ((hμ y).symm.trans he)
  have hy : y ∈ (⊥ : IntermediateField A Z) := by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun σ _ => hfix σ
  obtain ⟨a,ha⟩ := mem_bot.mp hy
  refine mem_bot.mpr ⟨a,(algebraMap P Ω).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply A P Ω,IsScalarTower.algebraMap_apply A Z Ω,ha]
  rfl

end Septic.Ninety
