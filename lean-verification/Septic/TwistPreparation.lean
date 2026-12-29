import Septic.OrbitTransfer
import Septic.RadicalDegree

/-! Записка 49, §4. Присоединение конечного набора квадратных корней
с сохранением допустимости и полной группы на каждом шаге. -/
namespace Septic
open Module IntermediateField Finset
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K F : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)

include hρ

theorem FullStage.square_finset (s : FullStage L F) {ι : Type} (u : ι → Ω)
    (hu : ∀ i, (u i)^2 ∈ F) (S : Finset ι) :
    FullStage L ((adjoin F (u '' (S : Set ι))).restrictScalars k) := by
  classical
  rw [restrictScalars_adjoin_eq_sup]
  induction S using Finset.induction_on with
  | empty => simpa using s
  | @insert i T hi ih =>
    let B := F ⊔ adjoin k (u '' (T : Set ι))
    have hz : (u i)^2 ∈ B := (show F ≤ B from le_sup_left) (hu i)
    obtain ⟨π,_⟩ := stage_action ρ y hρ ih.tower.le ih.inter
    have hh := ih.quadratic π 0 (- (⟨_,hz⟩ : B)) (z := u i) (by
      change (u i)^2+(0 : Ω)*u i + -((u i)^2) = 0
      ring)
    rw [restrictScalars_adjoin_eq_sup] at hh
    rw [coe_insert,Set.image_insert_eq,← Set.singleton_union,adjoin_union,sup_comm
      (adjoin k {u i}),← sup_assoc]
    exact hh

theorem FullStage.square_family (s : FullStage L F) {ι : Type} [Fintype ι] (u : ι → Ω)
    (a : ι → F) (hu : ∀ i, (u i)^2 = algebraMap F Ω (a i)) :
    let D := adjoin F (Set.range u)
    FullStage L (D.restrictScalars k) ∧ FiniteDimensional F D ∧
      finrank F D ≤ 2^Fintype.card ι := by
  have hh := FullStage.square_finset ρ y hρ s u (fun i => hu i ▸ (a i).property) univ
  rw [coe_univ,Set.image_univ] at hh
  exact ⟨hh,radical_bound hu⟩

end Septic
