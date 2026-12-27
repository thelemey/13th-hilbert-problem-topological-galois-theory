import Septic.RadicalLift
import Septic.RatioDegree
import Septic.SlotAction

/-! Записка 43, §6. Для координат r_i=ξ_i/ξ₀ действие имеет вид
r_i ↦ r_{g i}/r_{g 0}. Единственность продолжения даёт групповой закон. -/
namespace Septic
open Module

variable {E M T : Type} [Field E] [Field M] [Field T] [Algebra M T]
    {a : Label → M} {r : Label → T}

def RootRatios (a : Label → M) (r : Label → T) : Prop :=
  r 0 = 1 ∧ ∀ i, r i ^ 2 = algebraMap M T (a i / a 0)

theorem RootRatios.ne (hr : RootRatios a r) (ha : IndependentSquares a)
    (i : Label) : r i ≠ 0 := by
  intro he
  have hn := map_ne_zero (algebraMap M T) |>.mpr (div_ne_zero (ha.ne i) (ha.ne 0))
  apply hn
  rw [← hr.2 i,he,zero_pow (by decide : 2 ≠ 0)]

theorem RootRatios.pair (hr : RootRatios a r) (ha : IndependentSquares a)
    (i j : Label) : (r i / r j)^2 = algebraMap M T (a i/a j) := by
  rw [div_pow,hr.2,hr.2,← map_div₀,div_div_div_cancel_right₀ (ha.ne 0)]

variable [Algebra E M] [Algebra E T] [IsScalarTower E M T]
    [CharZero M] [FiniteDimensional E M] [FiniteDimensional M T]
    (π : A7 ≃* (M ≃ₐ[E] M)) (hπ : PermutesSeven π a)
    (ha : IndependentSquares a) (hr : RootRatios a r) (hd : finrank M T = 64)

include hπ ha hr hd in
theorem ratio_lift (g : A7) :
    ∃ γ : T ≃ₐ[E] T, (∀ z : M, γ (algebraMap M T z) = algebraMap M T (π g z)) ∧
      ∀ i : Label, γ (r i) = r (g • i) / r (g • (0 : Label)) := by
  have ha' := ha.ratios (Fin.succEmb 6) (fun _ => 0) (fun i _ => (Fin.succ_ne_zero i).symm)
  obtain ⟨γ,hg,hg'⟩ := radical_lift ha' (x := fun i => r i.succ)
    (fun i => hr.2 i.succ) hd (π g) (y := fun i => r (g • i.succ) / r (g • (0 : Label))) (by
      intro i
      rw [hr.pair ha,map_div₀ (π g),hπ,hπ]
      rfl)
  refine ⟨γ,hg,fun i => ?_⟩
  refine Fin.cases ?_ (fun j => hg' j) i
  rw [hr.1,map_one,div_self (hr.ne ha _)]

include hπ ha hr hd in
theorem ratio_action :
    ∃ γ : A7 →* (T ≃ₐ[E] T), (∀ g z, γ g (algebraMap M T z) = algebraMap M T (π g z)) ∧
      ∀ g (i : Label), γ g (r i) = r (g • i) / r (g • (0 : Label)) := by
  choose v hv hw using ratio_lift π hπ ha hr hd
  have ha' := ha.ratios (Fin.succEmb 6) (fun _ => 0) (fun i _ => (Fin.succ_ne_zero i).symm)
  refine ⟨⟨⟨v,?_⟩,?_⟩,hv,hw⟩
  · apply radical_ext ha' (x := fun i => r i.succ) (fun i => hr.2 i.succ) hd
    · intro z
      rw [hv,map_one]; rfl
    · intro i
      change v 1 (r i.succ) = r i.succ
      rw [hw,one_smul,one_smul,hr.1,div_one]
  · intro g h
    apply radical_ext ha' (x := fun i => r i.succ) (fun i => hr.2 i.succ) hd
    · intro z
      change v (g*h) _ = v g (v h _)
      rw [hv,hv,hv,map_mul]; rfl
    · intro i
      change v (g*h) (r i.succ) = v g (v h (r i.succ))
      rw [hw,hw,map_div₀,hw,hw,div_div_div_cancel_right₀ (hr.ne ha _),mul_smul,mul_smul]

end Septic
