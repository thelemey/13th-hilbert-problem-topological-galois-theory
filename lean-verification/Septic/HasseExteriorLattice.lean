import Septic.HassePrimal

/-! Записка 55. §4. Целочисленная решётка внешней степени. Оценка координат с единственным знаменателем Δ. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open scoped WithZero
variable {v : Valuation k ℤᵐ⁰} {z : Label → k}

theorem det_integral {A : Matrix Label Label k} (h : ∀ i j, v (A i j) ≤ 1) :
    v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  apply v.map_sum_le
  intro g _
  have hs : v (g.sign : k) = 1 := by
    rcases Int.units_eq_one_or g.sign with he|he <;> simp [he]
  rw [map_mul,hs,one_mul,map_prod]
  exact prod_le_one' (fun i _ => h (g i) i)

variable [CharP k 17]

def IntegralAt (v : Valuation k ℤᵐ⁰) (x : Exterior k four) : Prop :=
  ∀ F : Dual k (Exterior k four), (∀ y : Positions four → Label → k,
    (∀ a i, v (y a i) ≤ 1) → v (F (wedge y)) ≤ 1) → v (F x) ≤ 1

theorem cofactor_bound {x : Exterior k four} (hx : IntegralAt v x)
    (hz : ∀ i, v (z i) ≤ 1) (I : Parts four) :
    v (cofactor z I x) ≤ 1 := by
  apply hx
  intro y hy
  rw [cofactor_wedge,patched_apply]
  apply det_integral
  intro i j
  rw [Matrix.of_apply]
  rcases head_or_tail four i with hi|⟨a,rfl⟩
  · rw [patch_head _ _ _ hi,rows,map_pow]
    exact pow_le_one₀ zero_le' (hz j)
  rw [patch_tail];exact hy a j

theorem integral_of_coeffs {x : Exterior k four} (hi : Function.Injective z)
    (hz : ∀ i, v (z i) ≤ 1) (hc : ∀ I, v (coefficient z I x) ≤ 1) :
    IntegralAt v x := by
  intro F hF
  conv_lhs => rw [← expansion hi x,apply_combination (k:=k) (E:=Exterior k four) (ι:=Parts four) F (powerWedge z)
    (fun I => coefficient z I x)]
  apply v.map_sum_le
  intro I _
  apply val_mul_bound (hc I)
  apply hF
  intro a i
  rw [columns,map_pow]
  exact pow_le_one₀ zero_le' (hz i)

theorem integral_unit (hi : Function.Injective z) (hz : ∀ i, v (z i) ≤ 1)
    (hd : v (delta z) = 1) (x : Exterior k four) :
    IntegralAt v x ↔ ∀ I, v (coefficient z I x) ≤ 1 := by
  refine ⟨fun hx I => ?_,integral_of_coeffs hi hz⟩
  rw [coefficient,LinearMap.smul_apply,smul_eq_mul,map_mul,map_inv₀,hd,inv_one,one_mul]
  exact cofactor_bound hx hz I


end Wedges

end Septic.HasseWitt
