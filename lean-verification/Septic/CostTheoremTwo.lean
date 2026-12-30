import Septic.CostTensor
import Septic.CostLinear

/-! Записка 60. §§2–3. Теорема 2 для спуска полной алгебры торсора после произвольного конечного расширения. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω P : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    {K E F : IntermediateField k Ω} {u : List ℕ}
    {n : ℕ} {x : Fin n → P} {j : P →ₐ[k] Ω} {τ : A →* (P ≃ₐ[k] P)}
    {ρ : G →* (P ≃ₐ[k] P)} {φ : A →* G}

variable {d : ℕ}

def toAuxiliary (C : IntermediateField k P) (j : P →ₐ[k] Ω) (he : C.map j ≤ E) : C →ₐ[k] E :=
  (j.comp C.val).codRestrict E.toSubalgebra fun b => he ⟨b.val,b.property,rfl⟩

/-- Спуск полной алгебры после замены базы. В условии можно забыть действие группы
на модели, так что нижняя оценка применима также к эквивариантному спуску. -/
def FullDescent (ρ : G →* (P ≃ₐ[k] P)) (j : P →ₐ[k] Ω) (he : base ρ j ≤ E) (d : ℕ) : Prop :=
  let C := fixedField ρ.range
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  HasModel C P E d

variable [CharZero k] [CharZero Ω]

theorem FullDescent.route {he : base ρ j ≤ E} (h : FullDescent ρ j he d) :
    ∃ F, Route E F [d] ∧ ∀ z, j z ∈ F := by
  let C := fixedField ρ.range
  letI : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : FiniteDimensional C P :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield ρ.range P) P)
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C Ω := ((algebraMap E Ω).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : P →ₐ[C] Ω := ⟨j.toRingHom,fun _ => rfl⟩
  exact HasModel.route (C:=C) (P:=P) (E:=E) h f

variable [IsAlgClosed k]

theorem theorem_two (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (h : LinearAction ρ x) (hφ : Function.Injective φ)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he d) :
    IndexSum A d (extensionDegree (base ρ j) E) ∧
    indexGcd A d ∣ extensionDegree (base ρ j) E := by
  obtain ⟨F,hr,hf⟩ := hd.route
  have ha : LinearAction (ρ.comp φ) x := fun a => h (φ a)
  have heq := linear_indices hi ht hu hφ ha he hp hr hf
  rw [List.sum_singleton] at heq
  exact ⟨heq,heq.divides⟩

end Septic.Cost
