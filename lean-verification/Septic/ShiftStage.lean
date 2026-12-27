import Septic.ShiftSolution

/-! Записка 42, §8. Единый свидетель на нормальном этапе F/K,
если имеется поле кривой с точным действием и нет исходного сжатия. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

attribute [local instance] parameter_tower

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [CharZero k] [IsAlgClosed k]
    {K : IntermediateField k Ω} {L F : IntermediateField K Ω}
    [IsGalois K L] [Normal K F] [FiniteDimensional K F]

def CurveTarget (k : Type) [Field k] {F P : Type} [Field F] [Field P]
    [Algebra k P] [Algebra F P] (τ : A7 ≃* (P ≃ₐ[F] P)) : Prop :=
  ∃ D : IntermediateField k P, Algebra.trdeg k D = 1 ∧
    (∀ g : A7, ∀ z ∈ D, τ g z ∈ D) ∧ (∀ g : A7, (∀ z ∈ D, τ g z = z) → g = 1)

def CenteredShifts (k K : Type) [Field k] [Field K] [Algebra k K]
    {F P : Type} [Field F] [Field P] [Algebra k P] [Algebra K P] [Algebra F P]
    (τ : A7 ≃* (P ≃ₐ[F] P)) (x : Label → P) : Prop :=
  ∃ (z : F⟮x 0⟯) (y : Label → P), (z : P) = y 0 ∧
    Algebra.trace F F⟮x 0⟯ z = 0 ∧ y 0 ∉ (⊥ : IntermediateField F P) ∧
    Function.Injective y ∧ (∀ g i, τ g (y i) = y (g • i)) ∧ AllShifts k K y

set_option synthInstance.maxHeartbeats 75000 in
set_option maxHeartbeats 800000 in
theorem shifts_at_normal_stage (ρ : A7 ≃* (L ≃ₐ[K] L))
    (hk : Algebra.trdeg k K = 3) (hbad : ¬HasCompression k ρ) (hi : F ⊓ L = ⊥)
    (τ : A7 ≃* (composite L F ≃ₐ[F] composite L F))
    {x : Label → composite L F} (hτ : ∀ g i, τ g (x i) = x (g • i))
    (hx : Function.Injective x) (hc : CurveTarget k τ) :
    CenteredShifts k K τ x := by
  let P := composite L F
  let v := (toComposite L F).toAlgebra
  letI : Algebra L P := v
  letI : SMul L P := v.toSMul
  letI : IsScalarTower K L P := IsScalarTower.of_algebraMap_eq fun a =>
    ((toComposite L F).commutes a).symm
  letI : IsScalarTower k K P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  letI : IsGalois F P := isGalois_composite L F
  letI := Finite.of_equiv A7 τ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite F P
  letI := FiniteDimensional.trans K F P
  obtain ⟨A,ha⟩ := exists_degree_seven ρ
  have hn := normal_not_contains (P := P) (F := F) ρ (composite_intersection L F hi)
  have he := mt (compression_iff_bad_direction ρ A hk ha).mpr hbad
  obtain ⟨D,hd,hs,hf⟩ := hc
  exact common_witness ρ τ ha he hn hk hτ hx D hd hs hf

end Septic
