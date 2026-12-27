import Septic.SignedProjection
import Septic.MappedVelocities

/-! Записка 43, лемма 4. Шесть столбцов имеют ранг шесть.
Столбец b можно брать от любого дифференцирования, которое
изменяет хотя бы одно двойное отношение. -/
namespace Septic
open Module

variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [CharZero Ω] {l : Label → Ω} {t b : Label → F}

theorem kill_signed_part (h : SeparateSigns F l) (hi : Function.Injective t)
    {A B U V W L : Ω} (he : ∀ i, (A+B*algebraMap F Ω (t i))*l i =
      L * algebraMap F Ω (b i) + U + V*algebraMap F Ω (t i) + W*algebraMap F Ω (t i)^2) :
    A = 0 ∧ B = 0 := by
  apply signed_eliminate h hi (a := ![L,U,V,W]) (v := ![b,fun _ => 1,t,fun i => t i^2])
  intro i
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_pow,map_one,mul_one]
  rw [← add_assoc,← add_assoc]
  exact he i

theorem six_coefficients (h : SeparateSigns F l) (hi : Function.Injective t)
    (d : Derivation k Ω Ω) (hd : ∀ i, d (algebraMap F Ω (t i)) = algebraMap F Ω (b i))
    {j : Label} (hn : d (normalized (algebraMap F Ω ∘ t) j) ≠ 0)
    {A B U V W L : Ω} (he : ∀ i, (A+B*algebraMap F Ω (t i))*l i =
      L * algebraMap F Ω (b i) + U + V*algebraMap F Ω (t i) + W*algebraMap F Ω (t i)^2) :
    A = 0 ∧ B = 0 ∧ U = 0 ∧ V = 0 ∧ W = 0 ∧ L = 0 := by
  obtain ⟨rfl,rfl⟩ := kill_signed_part h hi he
  have hl : L = 0 := by
    by_contra hl
    apply hn
    apply normalized_of_velocity
    refine ⟨-U/L,-V/L,-W/L,fun i => ?_⟩
    simp only [Function.comp_apply,hd]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,eq_div_iff hl]
    linear_combination -(he i)
  subst L
  simp only [zero_mul,zero_add] at he
  obtain ⟨hu,hv,hw⟩ := quadratic_zero ((algebraMap F Ω).injective.comp hi)
    (U := U) (V := V) (W := W) (fun i => (he i).symm)
  exact ⟨rfl,rfl,hu,hv,hw,rfl⟩

end Septic
