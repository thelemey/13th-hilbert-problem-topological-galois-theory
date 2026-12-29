import Septic.FrobeniusRational
import Septic.FrobeniusRegular
import Septic.FrobeniusPeel

/-! Записка 54. §5. Каждая упорядоченная пара после снятия степеней задаёт ненулевую точную регулярную форму. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open Ninety
variable {z : Label → R} {s : R} {i j : Label} {τ : A7 →* (R ≃ₐ[k] R)}
    (hi : Function.Injective z) (he : ∀ g i, τ g (z i) = z (g • i)) (hij : i ≠ j)
    (hp : sevenPolynomial z = poly 14 s) (h : CurveField k R) (hd : d ≠ 0)
    (hn : ∀ i (a : R), a^17 ≠ z i)

def form (d : Derivation k R R) (y z : R) :=
  d (coord (y+z) (y*z)) / ordinate y z

omit [CharP R 17] [IsAlgClosed k] in
theorem form_neg (d : Derivation k R R) (y z : R) : form d z y = -form d y z := by
  rw [form,form,add_comm z y,mul_comm z y,antisymmetric,div_neg_eq_neg_div]

omit [CharP R 17] [IsAlgClosed k] in
theorem form_diag (d : Derivation k R R) (y : R) : form d y y = 0 := by
  simp only [form,ordinate,sub_self,zero_mul,zero_div,div_zero]

include hi he hij hp h

theorem form_regular (d : Derivation k R R) : RegularForm d (form d (z i) (z j)) := by
  obtain ⟨_,_,hw,hc,_⟩ := pair_model hi he hij hp
  exact regular h d hw hc

omit h [IsAlgClosed k] in
theorem form_exact (d : Derivation k R R) :
    d (primitive (coord (z i+z j) (z i*z j)) (ordinate (z i) (z j))) = form d (z i) (z j) := by
  obtain ⟨_,_,hw,hc,_⟩ := pair_model hi he hij hp
  exact exact_differential d hw hc

include hd hn
theorem form_ne : form d (z i) (z j) ≠ 0 := by
  let t := coord (z i+z j) (z i*z j)
  let w := ordinate (z i) (z j)
  obtain ⟨_,_,hw,hc,_,_,hy⟩ := pair_model hi he hij hp
  refine div_ne_zero (show d t ≠ 0 from ?_) hw
  intro ht
  have hh : 2*w*d w = (21*t^2-5)*d t := cubic_derivative d hc
  rw [ht,mul_zero] at hh
  have hu := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (two_ne R) hw)
  have hl : ordered k (z i) (z j) ≤ pBase k R := by
    rw [hy]
    exact ordered_le.mpr ⟨(kernel h hd).mp ht,(kernel h hd).mp hu⟩
  obtain ⟨a,_,ha⟩ := mem_powers.mp (ordered_le.mp hl).1
  exact hn i a ha

end Septic.Frobenius
