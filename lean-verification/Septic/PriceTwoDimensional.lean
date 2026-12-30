import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.FinCases

/-! Записка 58. §5. Инволюции определителя один в размерности два и простые группы. -/
namespace Septic.Price
open Equiv Matrix
open scoped Classical
variable {k G : Type} [Field k] [CharZero k] [Group G]

private theorem neg_fixed {x : k} (h : x = -x) : x = 0 := by
  have he : (2 : k)*x = 0 := by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

theorem scalar_involution {M : Matrix (Fin 2) (Fin 2) k}
    (hd : M.det = 1) (hm : M*M = 1) : M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
  have ha : M = adjugate M := by
    calc
      M = M * (M * adjugate M) := by rw [mul_adjugate,hd,one_smul,mul_one]
      _ = adjugate M := by rw [← mul_assoc,hm,one_mul]
  rw [adjugate_fin_two] at ha
  have he : M 1 1 = M 0 0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 1) ha
  have h₁ : M 0 1 = 0 := neg_fixed (congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 1) ha)
  have h₂ : M 1 0 = 0 := neg_fixed (congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 0) ha)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he,h₁,h₂]

theorem trivial_character [IsSimpleGroup G] (hz : Subgroup.center G = ⊥)
    {A : Type} [CommMonoid A] (χ : G →* A) (g : G) : χ g = 1 := by
  rcases χ.normal_ker.eq_bot_or_eq_top with h|h
  · have hi := (MonoidHom.ker_eq_bot_iff χ).mp h
    obtain ⟨x,hx⟩ := exists_ne (1 : G)
    have hm : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y =>
      hi (by rw [map_mul,map_mul,mul_comm])
    exact (hx (Subgroup.mem_bot.mp (hz ▸ hm))).elim
  exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top g)

theorem no_simple_two [IsSimpleGroup G] (hz : Subgroup.center G = ⊥)
    {t : G} (ht : orderOf t = 2) (f : G →* Matrix (Fin 2) (Fin 2) k) :
    ¬ Function.Injective f := by
  intro hi
  have hd : (f t).det = 1 := trivial_character hz (detMonoidHom.comp f) t
  have hm : f t * f t = 1 := by
    have he := pow_orderOf_eq_one t
    rw [ht] at he
    rw [← map_mul,← pow_two,he,map_one]
  have hs := scalar_involution hd hm
  have hc : t ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply hi
    rw [map_mul,map_mul,hs,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  rw [hz,Subgroup.mem_bot] at hc
  rw [hc,orderOf_one] at ht
  omega

end Septic.Price
