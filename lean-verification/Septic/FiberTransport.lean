import Septic.RatioTransport
import Septic.CarriedProfile
import Septic.FiberBase
import Septic.CrossAction

/-! Записка 45. Перестановка корней сохраняет относительное
алгебраическое замыкание поля двойных отношений квадратов.
Отсюда получается перенос мест, в том числе при действии на константах. -/
namespace Septic
open Finset
open scoped WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {y t : Label → M} {p q s : M}
    {v' : Valuation M ℤᵐ⁰} {g : A7}
    {k : Type} [Field k] [Algebra k M] {σ : M ≃ₐ[k] M}

theorem preserved_fiber_base (hi : Function.Injective y) (hy : ∀ i, σ (y i) = y (g • i))
    (r : Realizes k y) : ∀ a ∈ fiberBase k y, σ a ∈ fiberBase k y := by
  let z := fun i => y i ^ 2
  let C := crossField k z
  have he (i) : σ (z i) = z (g • i) := by simp [z,hy]
  have hc : C ≤ C.comap σ.toAlgHom := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change σ (normalized z i) ∈ C
    rw [map_normalized he]
    exact cross_mem k (square_injective r hi) _ _ _ _
  intro a ha
  change σ a ∈ algebraicClosure C M
  change a ∈ algebraicClosure C M at ha
  exact mem_algebraicClosure_iff.mpr (transport_algebraic σ.toRingEquiv.toRingHom
    (fun a : C => algebraic_mem_of (hc a.property)) (mem_algebraicClosure_iff.mp ha))

theorem transport_place (r : Realizes k y) (hi : Function.Injective y)
    (hv : Function.Surjective v) (hd : ∀ a ∈ fiberBase k y, a ∈ v.valuationSubring) (g : A7) :
    ∃ v' : Valuation M ℤᵐ⁰, Function.Surjective v' ∧
      (∀ a ∈ fiberBase k y, a ∈ v'.valuationSubring) ∧ RatioTransport v v' y g := by
  obtain ⟨σ,hσ⟩ := r g
  have hh (i : Label) : σ.symm (y i) = y (g⁻¹ • i) := by
    apply σ.injective
    rw [σ.apply_symm_apply,hσ,smul_inv_smul]
  let w := v.comap σ.symm.toRingEquiv.toRingHom
  have he (a : M) : w (σ a) = v a := congrArg v (σ.symm_apply_apply a)
  refine ⟨w,?_,fun a ha => hd _ (preserved_fiber_base hi hh r a ha),RatioTransport.of_map hσ he⟩
  intro b
  obtain ⟨a,rfl⟩ := hv b
  exact ⟨σ a,he a⟩

theorem RatioTransport.carried {d e : SignProfile} (R : RatioTransport v v' y g)
    (h : BranchFiber y t p q s) (ht : ∀ i, v (t i) ≤ 1) (hv : SeparatedValues v t)
    (ht' : ∀ i, v' (t i) ≤ 1) (hv' : SeparatedValues v' t)
    (hd : IntrinsicProfile v y t p d) (he : IntrinsicProfile v' y t p e) :
    d.Carried e g := by
  have hm (i : Label) : d.mark = some i ↔ e.mark = some (g • i) := by
    rw [hd.1,he.1,R.mult h ht hv ht' hv']
  apply SignProfile.carried_of_same hm
  intro i j hi hj
  rw [hd.2 i j hi hj,he.2 _ _ (mt (hm i).mpr hi) (mt (hm j).mpr hj),R.units]

end Septic
