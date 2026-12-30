import Septic.PricePlaneLower
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.ZMod.Basic

/-! Записка 58. §4. Группа обратимых двоичных матриц размера три и её действие на семи векторах. -/
namespace Septic.Price
open Equiv
open scoped Classical
namespace Binary

abbrev V := Fin 3 → ZMod 2
abbrev J := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)
abbrev Points := {x : V // x ≠ 0}

theorem size : Nat.card J = 168 := by
  rw [Matrix.card_GL_field,ZMod.card]
  decide +kernel

theorem seven : Fintype.card Points = 7 := by
  rw [Fintype.card_subtype_compl (fun x : V => x = 0),Fintype.card_subtype_eq,
    Fintype.card_fun,ZMod.card,Fintype.card_fin]
  decide

noncomputable def act : J ≃* (V ≃ₗ[ZMod 2] V) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

noncomputable def points : J →* Perm Points where
  toFun g := (act g).toEquiv.subtypeEquiv (fun _ => (map_ne_zero_iff (act g) (act g).injective).symm)
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change act 1 x.val = x.val
    rw [map_one];rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change act (g*h) x.val = act g (act h x.val)
    rw [map_mul];rfl

theorem faithful : Function.Injective points := by
  intro g h he
  apply act.injective
  apply LinearEquiv.ext
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun he (⟨x,hx⟩ : Points))

theorem embedding : ∃ f : J →* Perm Label, Function.Injective f ∧ ∀ g, f g ∈ A7 := by
  let e : Points ≃ Label := Fintype.equivOfCardEq (seven.trans (Fintype.card_fin 7).symm)
  let f := e.permCongrHom.toMonoidHom.comp points
  have hi : Function.Injective f := e.permCongrHom.injective.comp faithful
  have hc : Nat.card f.range = 168 := (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans size
  exact ⟨f,hi,fun g => order_168_even hc ⟨g,rfl⟩⟩

open Cost Torus Descent
theorem lower {k P Ω : Type} [Field k] [Field P] [Field Ω] [Algebra k P] [Algebra k Ω]
    [IsAlgClosed k] [CharZero k] [CharZero Ω] [IsAlgClosed Ω]
    {n : ℕ} {x : Fin n → P} {ρ : J →* (P ≃ₐ[k] P)} (j : P →ₐ[k] Ω)
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (hl : LinearAction ρ x) :
    4 ≤ price ρ j 1 := by
  obtain ⟨_,h,_⟩ := embedding
  exact plane_lower h size j hi ht hu hl

end Binary

end Septic.Price
