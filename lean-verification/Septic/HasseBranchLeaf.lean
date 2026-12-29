import Septic.HasseBranchBlowup

/-! Записка 55. §4. Подъём простых корней и действие инволюции на всех решениях. -/
namespace Septic.HasseWitt
open Finset Frobenius
open Polynomial hiding constantCoeff
open scoped Classical PowerSeries
variable {k : Type} [Field k] {a b : k}

namespace Branch
open PowerSeries (constantCoeff rescale)
local notation "Z" => PowerSeries.X
local notation "η" => PowerSeries.C
variable {Q : k[X]}
set_option maxHeartbeats 600000

def Solves (a : k) (x : k⟦X⟧) := (poly (η a + Z^2)).eval x = 0

theorem ram_C (a : k) : ram k (η a) = η a := (ram k).commutes a

theorem rescale_C (a : k) : rescale (-1:k) (η a) = η a :=
  (congrArg (rescale (-1:k)) (ram_C a).symm).trans ((ram_fixed (η a)).trans (ram_C a))

theorem rescale_constant (x : k⟦X⟧) : constantCoeff (rescale (-1:k) x) = constantCoeff x := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,pow_zero,one_mul] using
    PowerSeries.coeff_rescale x (-1:k) 0

theorem twice (x : k⟦X⟧) : rescale (-1:k) (rescale (-1:k) x) = x := by
  rw [PowerSeries.rescale_rescale,neg_mul_neg,one_mul,PowerSeries.rescale_one]
  rfl

theorem Solves.conjugate {x : k⟦X⟧} (hx : Solves a x) : Solves a (rescale (-1:k) x) := by
  unfold Solves at *
  have he := congrArg (rescale (-1:k)) hx
  rwa [← Polynomial.eval₂_at_apply,← Polynomial.eval_map,poly_map,map_add,map_pow,
    rescale_C,PowerSeries.rescale_neg_one_X,neg_sq,map_zero] at he

theorem leaf (hb : (family a).IsRoot b) (hd : (family a).derivative.eval b ≠ 0) :
    ∃ x, Solves a x ∧ constantCoeff x = b ∧ rescale (-1:k) x = x := by
  have he : (poly (η a+Z)).map constantCoeff = family a := by
    rw [poly_map,map_add,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero]
    rfl
  obtain ⟨y,hy,hc⟩ := lift_root (poly (η a+Z)) b (by rw [he];exact hb) (by rwa [he])
  refine ⟨ram k y,?_,(constant_ram y).trans hc,ram_fixed y⟩
  have hh := congrArg (ram k).toRingHom hy
  rw [← Polynomial.eval₂_at_apply,← Polynomial.eval_map,poly_map,map_add,map_zero] at hh
  change (poly (ram k (η a)+ram k Z)).eval (ram k y) = 0 at hh
  rwa [ram_C,ram_X] at hh


end Branch

end Septic.HasseWitt
