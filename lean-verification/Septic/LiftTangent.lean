import Septic.DiagramNewton
import Septic.SpecialRoot

/-! Записка 47. Согласованный подъём скалярного корня и его
трёх производных из поля вычетов. -/
namespace Septic.Diagram
open Polynomial IsLocalRing
variable {R S : Type} [CommRing R] [CommRing S]

theorem mapped_eval (f : R →+* S) (p : Polynomial R) (z : R) :
    (p.map f).eval (f z) = f (p.eval z) := by
  rw [eval_map,eval₂_at_apply]

theorem scalar_map (f : R →+* S) (p : Polynomial (Tangent R)) :
    (p.map (jetMap f)).map (scalarPart S) = (p.map (scalarPart R)).map f := by
  rw [Polynomial.map_map,Polynomial.map_map]
  rfl

theorem scalar_map_slope (f : R →+* S) (p : Polynomial (Tangent R)) (z : R) :
    ((p.map (jetMap f)).map (scalarPart S)).derivative.eval (f z) =
    f ((p.map (scalarPart R)).derivative.eval z) := by
  rw [scalar_map,derivative_map,mapped_eval]

variable {M : Type} [Field M] {V : ValuationSubring M}

theorem lift_unit_lead [IsAlgClosed M] {P : Polynomial V} {a : Resid V}
    (h : IsUnit P.leadingCoeff) (ha : (P.map (IsLocalRing.residue V)).eval a = 0) :
    ∃ z : V, P.eval z = 0 ∧ IsLocalRing.residue V z = a := by
  obtain ⟨b,hb⟩ := h.exists_left_inv
  obtain ⟨z,hz,he⟩ := lift_residue_root (monic_C_mul_of_mul_leadingCoeff_eq_one hb)
    (a := a) (by rw [Polynomial.map_mul,eval_mul,ha,mul_zero])
  rw [eval_mul,eval_C] at hz
  exact ⟨z,(mul_eq_zero.mp hz).resolve_left (left_ne_zero_of_mul_eq_one hb),he⟩

theorem match_simple_jet (p : Polynomial (Tangent V)) {z : V}
    {y : Tangent (Resid V)} (he : IsLocalRing.residue V z = y.fst)
    (hz : (p.map (scalarPart V)).eval z = 0)
    (hy : (p.map (jetMap (IsLocalRing.residue V))).eval y = 0)
    (hd : ((p.map (jetMap (IsLocalRing.residue V))).derivative.eval y).fst ≠ 0) :
    ∃ w : Tangent V, w.fst = z ∧ p.eval w = 0 ∧ jetMap (IsLocalRing.residue V) w = y := by
  rw [scalar_derivative,← he,scalar_map_slope] at hd
  obtain ⟨w,hw,hp⟩ := jet_newton p hz ((residue_ne_zero_iff_isUnit _).mp hd)
  refine ⟨w,hw,hp,jet_unique _ ?_ hy ?_ ?_⟩
  · rw [mapped_eval,hp,map_zero]
  · rw [jetMap_fst,hw,he]
  · rw [jetMap_fst,hw,scalar_map_slope]
    exact isUnit_iff_ne_zero.mpr hd

theorem lift_simple_jet [IsAlgClosed M] (p : Polynomial (Tangent V))
    {y : Tangent (Resid V)} (hl : IsUnit (p.map (scalarPart V)).leadingCoeff)
    (hy : (p.map (jetMap (IsLocalRing.residue V))).eval y = 0)
    (hd : ((p.map (jetMap (IsLocalRing.residue V))).derivative.eval y).fst ≠ 0) :
    ∃ w : Tangent V, p.eval w = 0 ∧ jetMap (IsLocalRing.residue V) w = y := by
  have hh := congrArg TrivSqZeroExt.fst hy
  rw [scalar_eval,scalar_map,TrivSqZeroExt.fst_zero] at hh
  obtain ⟨z,hz,he⟩ := lift_unit_lead hl hh
  obtain ⟨w,_,hw⟩ := match_simple_jet p he hz hy hd
  exact ⟨w,hw⟩

end Septic.Diagram
