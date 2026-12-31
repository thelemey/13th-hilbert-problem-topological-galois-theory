import Septic.CurveIndexArcRigid
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Записка 04. §2, лемма 3. У остаточной кубики нет полиномиального корня. -/
namespace Septic.CurveIndex
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {F : Type} [Field F] {a b d : F}

theorem quartic_comp (p : F[X]) :
    (remQuartic (X : F[X])).comp p = remQuartic p := by
  simp [remQuartic,add_comp,mul_comp,pow_comp,ofNat_comp]

theorem rem_no_poly [CharZero F] (p : F[X]) : remCubic X p ≠ 0 := by
  intro h
  have he : remQuartic p = remQuartic X := sub_eq_zero.mp (by rw [rem_identity,h,mul_zero])
  have hd : (remQuartic (X : F[X])).natDegree = 4 := by unfold remQuartic;compute_degree!
  have hh := congrArg natDegree ((quartic_comp p).trans he)
  rw [natDegree_comp,hd] at hh
  have hp : p.natDegree = 1 := by omega
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp.le
  have ha : a ≠ 0 := by
    intro hz
    simp [hz] at hp
  have hf (t : F) : remQuartic (a*t+b) = remQuartic t := by
    simpa [remQuartic] using congrArg (eval t) he
  obtain ⟨rfl,rfl⟩ := rem_rigid ha hf
  have hu := congrArg (eval 0) h
  norm_num [remCubic] at hu

end Septic.CurveIndex
