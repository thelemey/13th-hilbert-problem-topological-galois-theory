import Septic.VandermondeSign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas

/-! Записка 40, §5. Аффинные струи конечного порядка.
Обратимость определителя проверяется в поле вычетов. -/
namespace Septic
open Ideal Matrix

variable {R : Type} [CommRing R] (m : Ideal R) (r : ℕ)

abbrev Jet := R ⧸ m^(r+1)

def residue : Jet m r →+* R ⧸ m :=
  Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero r))

theorem jet_nilpotent {a : Jet m r} (ha : residue m r a = 0) : a^(r+1) = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk m x = 0 at ha
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp ha) _

variable [m.IsMaximal]

theorem jet_unit {a : Jet m r} (ha : residue m r a ≠ 0) : IsUnit a := by
  letI := Ideal.Quotient.field m
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (residue m r a)⁻¹
  let b := Ideal.Quotient.mk (m^(r+1)) x
  have he : residue m r b = (residue m r a)⁻¹ := hx
  have h : IsNilpotent (a*b-1) := by
    refine ⟨r+1,jet_nilpotent m r ?_⟩
    rw [map_sub,map_mul,he,map_one,mul_inv_cancel₀ ha,sub_self]
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa only [add_sub_cancel] using h.isUnit_one_add)

theorem jet_interpolation {n : ℕ} (x y : Fin n → Jet m r)
    (hx : Function.Injective (residue m r ∘ x)) :
    ∃ a : Fin n → Jet m r, ∀ i, ∑ j, a j * x i ^ j.val = y i := by
  have hu : IsUnit (vandermonde x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply jet_unit m r
    rw [RingHom.map_det]
    have he : (vandermonde x).map (residue m r) = vandermonde (residue m r ∘ x) := by
      ext i j
      simp only [Matrix.map_apply,vandermonde_apply,Function.comp_apply,map_pow]
    change ((vandermonde x).map (residue m r)).det ≠ 0
    rw [he]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
  refine ⟨a,fun i => Eq.trans ?_ (congrFun ha i)⟩
  simp only [Matrix.mulVec,dotProduct,vandermonde_apply,mul_comm]

end Septic
