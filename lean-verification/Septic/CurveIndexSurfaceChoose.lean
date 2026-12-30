import Septic.CurveIndexSurfaceSmall
import Septic.MotionsMatrixBasis
import Septic.MotionsStableModel

/-! Записка 04. §7. Выбор трёх строк в поле констант для заданного действия на семи метках. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Motions
open scoped Classical Matrix IntermediateField
variable {C₀ E G : Type} [Field C₀] [Field E] [Group G]
    [Algebra C₀ E]
    {v : Fin 3 × FrameSlot → C₀} {q : Fin 3 → E} {x : Fin 7 → E} {S : Set E}
    {σ : G →* (E ≃ₐ[C₀] E)} {π : G →* Equiv.Perm (Fin 7)}

theorem choose_section [Finite G] [CharZero C₀] [IsAlgClosed C₀] [Algebra ℚ C₀]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ C₀) (hE : (⊤ : IntermediateField C₀ E).FG)
    (hi : Function.Injective x) (hq : AlgebraicIndependent C₀ q)
    (hp : ∀ g i, σ g (x i) = x (π g i)) (hs : ∀ g i, σ g (q i) = q i) :
    SurfaceSection σ π := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap C₀ E).injective
  letI : Algebra ℚ E := ((algebraMap C₀ E).comp (algebraMap ℚ C₀)).toAlgebra
  letI : IsScalarTower ℚ C₀ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨S,hS,hm,he,_⟩ := stable_model σ hE ((Set.finite_range x).union (Set.finite_range q))
  obtain ⟨F,_,_,_,_,_,u,hu,ha⟩ := countable_constants hk hS
  obtain ⟨K,_,_,_,_,_,_,_,_,v,hv,hv'⟩ := matrix_basis (Fin 3 × FrameSlot) hu ha
  exact small_section he (fun _ h => hm (Or.inl h)) (fun _ h => hm (Or.inr h)) hv hv' hi hq hp hs

end Septic.CurveIndex
