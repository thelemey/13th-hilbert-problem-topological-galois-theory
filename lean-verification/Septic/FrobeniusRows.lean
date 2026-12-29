import Septic.FrobeniusJacobian
import Septic.FrobeniusForm
import Septic.FrobeniusNumerator

/-! Записка 54. §5. На семёрке корней сумма каждой строки форм равна нулю. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
variable {k : Type} [Field k] [Algebra k R] (d : Derivation k R R)
variable {s : R}

theorem form_formula (hn : y ≠ z) (hy : Ninety.f 14 y = s) (hz : Ninety.f 14 z = s)
    (h₀ : y+z ≠ 0) (h₁ : y+z ≠ 1) (h₃ : y+z ≠ 3) :
    velocity 14 y * velocity 14 z * form d y z = -4 * numerator y z * d s := by
  let u := y+z
  let v := y*z
  let t := coord u v
  let w := ordinate y z
  let a := bottomCubic u v
  let b := topCubic u v
  let E := velocity 14 y * velocity 14 z
  have he : sextic u v = 0 := on_sextic hn (hy.trans hz.symm)
  have ha : a ≠ 0 := bottom_ne he h₀ h₁ h₃
  have ht : t ≠ 0 := coord_ne he h₀ h₁ h₃
  have hw : w ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn)
    (denom_ne he h₀ h₁ h₃)) ht
  have hb : b = t*a := (div_mul_cancel₀ _ ha).symm
  have hwt : w*t = (y-z)*denom t := div_mul_cancel₀ _ ht
  obtain ⟨hu,hv⟩ := symmetric_velocity d hn hy hz
  have hd : E * d t * a^2 = -jac u v * ((y-z)^2*d s) := jac_diff d ha hu hv
  have hj : jac u v = 4*(denom t*a^3) := by
    rw [jac_eq he,homogeneous_eq _ _ ha]
    rfl
  change E * (d t / w) = -4*((y-z)*b)*d s
  rw [← mul_div_assoc,div_eq_iff hw]
  apply mul_right_cancel₀ (pow_ne_zero 2 ha)
  rw [hd,hj,hb]
  linear_combination 4*(y-z)*d s*a^3*hwt

variable {x : Label → R} {τ : A7 →* (R ≃ₐ[k] R)}
    (hi : Function.Injective x) (he : ∀ g i, τ g (x i) = x (g • i))
    (hp : sevenPolynomial x = poly 14 s)
include hi he hp

theorem weighted (i j : Label) :
    form d (x i) (x j) =
      (-4 * d s / velocity 14 (x i)) * (numerator (x i) (x j) / velocity 14 (x j)) := by
  by_cases hij : i = j
  · rw [hij,form_diag,numerator,sub_self,zero_mul,zero_div,mul_zero]
  have hh : sevenPolynomial x = poly (algebraMap k R 14) s := by rw [map_ofNat,hp]
  have hf (a) : Ninety.f 14 (x a) = s := by
    simpa only [map_ofNat] using Ninety.root hh a
  obtain ⟨h₀,h₁,h₃⟩ := good_sum hi he hij
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (velocity_ne hi hp i) (velocity_ne hi hp j))]
  linear_combination form_formula d (hi.ne hij) (hf i) (hf j) h₀ h₁ h₃

theorem row_zero (i : Label) : ∑ j, form d (x i) (x j) = 0 := by
  simp only [weighted d hi he hp,← Finset.mul_sum,weight_row hi hp,mul_zero]

theorem row_erase (i : Label) : ∑ j ∈ Finset.univ.erase i, form d (x i) (x j) = 0 := by
  have hh := row_zero d hi he hp i
  rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i),form_diag,zero_add] at hh

end Septic.Frobenius
