import Septic.JacobianIndependence
import Septic.HamiltonPoints

/-! Записка 49, предложение 3. Полиномиальный критерий ранга три
в координатах значений и первых производных. Каждая строка якобиана
умножается на квадрат соответствующего знаменателя. -/
namespace Septic.Control
open Diagram IntermediateField
variable {R : Type} [CommRing R] {k M : Type} [Field k] [Field M] [Algebra k M]
    {x t : Label → M} {d : Fin 3 → Derivation k M M}

def den (t : Label → R) (i : Label) := (t i-t 2)*(t 1-t 0)

def numerator (t : Label → R) (i : Label) := (t i-t 0)*(t 1-t 2)

def diff (t v : Label → R) (i j l n : Label) :=
  (v i-v j)*(t l-t n)+(t i-t j)*(v l-v n)

def rate (t v : Label → R) (i : Label) :=
  diff t v i 0 1 2 * den t i - numerator t i * diff t v i 2 1 0

def rows (t : Label → R) (v : Fin 3 → Label → R) : Form R :=
  fun i j => rate t (v j) (crossSlots i)

theorem den_ne (hi : Function.Injective t) (i : Fin 3) : den t (crossSlots i) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hi.ne ((by decide : ∀ l, crossSlots l ≠ 2) i)))
    (sub_ne_zero.mpr (hi.ne (by decide)))

theorem rate_eq (hi : Function.Injective t) (δ : Derivation k M M) (i : Fin 3) :
    rate t (δ ∘ t) (crossSlots i) =
      (den t (crossSlots i))^2 * δ (normalized t (crossSlots i)) := by
  let m := crossSlots i
  have he : numerator t m = den t m * normalized t m :=
    (mul_div_cancel₀ _ (den_ne hi i)).symm
  have hh := congrArg δ he
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul] at hh
  have hu : δ (numerator t m) = diff t (δ ∘ t) m 0 1 2 := by
    simp [numerator,diff,δ.leibniz,mul_comm,add_comm]
  have hv : δ (den t m) = diff t (δ ∘ t) m 2 1 0 := by
    simp [den,diff,δ.leibniz,mul_comm,add_comm]
  change rate t (δ ∘ t) m = den t m ^ 2 * δ (normalized t m)
  rw [rate,← hu,← hv,hh,he]
  ring

theorem det_scale (hi : Function.Injective t) (d : Fin 3 → Derivation k M M) :
    determinant (rows t (fun j => d j ∘ t)) =
      (den t (crossSlots 0))^2 * (den t (crossSlots 1))^2 * (den t (crossSlots 2))^2 *
        determinant (Diagram.jacobian d (normalized t ∘ crossSlots)) := by
  simp [determinant,normal,rows,rate_eq hi,Diagram.jacobian,gradientRow]
  ring

theorem ranking [CharZero M] (hi : Function.Injective t) (hm : Algebra.trdeg k M = 3)
    (hd : determinant (rows t (fun j => d j ∘ t)) ≠ 0) : crossRank k t = 3 := by
  rw [det_scale hi] at hd
  have he := independent_of_jacobian (right_ne_zero_of_mul hd)
  let y (i : Fin 3) : crossField k t :=
    ⟨_,subset_adjoin k _ (Set.mem_range_self (crossSlots i))⟩
  have hh : AlgebraicIndependent k y := AlgebraicIndependent.of_comp (crossField k t).val he
  exact le_antisymm ((crossRank_le k t).trans hm.le)
    (by simpa using hh.cardinalMk_le_trdeg)

theorem witness [CharZero M] (hi : Function.Injective x) (h : theta k x ≠ 0) :
    ∃ d : Fin 3 → Derivation k M M, determinant (rows x (fun j => d j ∘ x)) ≠ 0 := by
  obtain ⟨d,hd⟩ := (wedge_ne_iff_coordinates k (normalized x ∘ crossSlots)).mp h
  simp only [Function.comp_apply] at hd
  have he : determinant (Diagram.jacobian d (normalized x ∘ crossSlots)) = 1 := by
    simp [determinant,normal,Diagram.jacobian,gradientRow,hd]
  refine ⟨d,?_⟩
  rw [det_scale hi,he,mul_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (den_ne hi 0)) (pow_ne_zero 2 (den_ne hi 1)))
    (pow_ne_zero 2 (den_ne hi 2))

end Septic.Control
