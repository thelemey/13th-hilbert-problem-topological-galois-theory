import Septic.HasseBranchHensel
import Septic.HasseOrdering
import Septic.SepticTangent

/-! Записка 55. §4. Подстановка t = a + z², x = b + zY и уравнение для линейного члена двойного корня. -/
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

noncomputable def poly {R : Type} [CommRing R] (t : R) :=
  Diagram.septicOver t t (t^6)

theorem poly_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    (poly t).map φ = poly (φ t) := by
  simp only [poly,Diagram.septicOver_map,map_pow]

theorem poly_eval {R : Type} [CommRing R] (t u : R) :
    (poly t).eval u = u^7 + t*u^3 + t*u^2 + t^6*u + 1 := Diagram.septicOver_eval _ _ _ _

def tangentSix {R : Type} [CommRing R] (x s : R) :=
  6*x^5 + 15*x^4*s + 20*x^3*s^2 + 15*x^2*s^3 + 6*x*s^4 + s^5

theorem poly_shift {R : Type} [CommRing R] (x s u : R) :
    (poly (x+s)).eval u = (poly x).eval u + s*(u^3+u^2+tangentSix x s*u) := by
  rw [poly_eval,poly_eval,tangentSix]
  ring

noncomputable def axis (b : k) : Polynomial k⟦X⟧ := C (η b) + C Z * X

noncomputable def transform (a b : k) (Q : k[X]) : Polynomial k⟦X⟧ :=
  X^2 * (Q.map η).comp (axis b) +
    ((axis b)^3 + (axis b)^2 + C (tangentSix (η a) (Z^2)) * axis b)

theorem transformed (hq : family a = (X-C b)^2 * Q) (v : k⟦X⟧) :
    (poly (η a+Z^2)).eval (η b+Z*v) = Z^2 * (transform a b Q).eval v := by
  have he : poly (η a) = (X-C (η b))^2 * Q.map η := by
    have hh := congrArg (Polynomial.map (η : k →+* k⟦X⟧)) hq
    change (poly a).map η = _ at hh
    rwa [poly_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] at hh
  rw [poly_shift,he]
  simp only [transform,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_comp,
    axis]
  ring

theorem transform_reduction (a b : k) (Q : k[X]) :
    (transform a b Q).map constantCoeff = X^2 * C (Q.eval b) + C (ft a b) := by
  have hq : (Q.map (η : k →+* k⟦X⟧)).map constantCoeff = Q := by
    rw [Polynomial.map_map,show constantCoeff.comp (η : k →+* k⟦X⟧) = RingHom.id k from
      RingHom.ext fun c => PowerSeries.constantCoeff_C c,Polynomial.map_id]
  have hb : (axis b).map constantCoeff = C b := by simp [axis]
  simp only [transform,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,
    map_comp,hq,hb,map_C,comp_C,tangentSix]
  simp [ft,map_ofNat]


end Branch

end Septic.HasseWitt
