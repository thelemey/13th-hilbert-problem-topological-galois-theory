import Septic.CurveIndexPencilSections

/-! Записка 04. §§4, 7. Действие на поднятых координатах и линеаризованное расслоение. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : PencilModel k j s z)
open Price
include m

theorem PencilModel.action :
    ∃ τ : Perm Label →* (M ≃ₐ[k] M), Function.Injective τ ∧
      (∀ g, τ g s = s) ∧ (∀ g i, τ g (z i) = z (g i)) ∧
      (∀ g i, τ g (lifted j z i) = lifted j z (g i)) := by
  obtain ⟨ρ,hρ⟩ := m.galois
  let τ : Perm Label →* (M ≃ₐ[k] M) :=
    { toFun := fun g => (ρ g).restrictScalars k
      map_one' := by rw [map_one];rfl
      map_mul' := fun g h => by rw [map_mul];rfl }
  have he (g i) : τ g (z i) = z (g i) := hρ g i
  refine ⟨τ,?_,fun g => Ninety.fixes (ρ g),he,?_⟩
  · intro g h hh
    apply ρ.injective
    exact AlgEquiv.ext fun a => DFunLike.congr_fun hh a
  intro g i
  unfold lifted liftMark
  split_ifs <;> simp only [map_div₀,map_pow,map_add,map_one,he]

theorem PencilModel.bundle {G : Type} [Group G] {τ : G →* (M ≃ₐ[k] M)}
    (ht : ∀ g, τ g s = s) : Bundle τ (pencilDegree j) := by
  obtain ⟨B⟩ := m.layers
  refine ⟨B.hyperplane,_,B.support,B.degree m.shape,fun g => B.stable _ (ht g),
    lifted j z 0,(pencil_at m.roots 0).lift_ne m.shape m.ne,fun w => ?_⟩
  rw [m.section_order B]
  split <;> decide

theorem PencilModel.alternating :
    ∃ τ : A7 →* (M ≃ₐ[k] M), Function.Injective τ ∧
      (∀ g, τ g s = s) ∧ (∀ g i, τ g (z i) = z (g.val i)) ∧
      (∀ g i, τ g (lifted j z i) = lifted j z (g.val i)) ∧ Bundle τ (pencilDegree j) := by
  obtain ⟨ρ,hi,hs,hz,hx⟩ := m.action
  let τ := ρ.comp (alternatingGroup Label).subtype
  have ht (g : A7) : τ g s = s := hs g.val
  exact ⟨τ,hi.comp Subtype.val_injective,ht,fun g => hz g.val,fun g => hx g.val,m.bundle ht⟩

end Septic.CurveIndex
