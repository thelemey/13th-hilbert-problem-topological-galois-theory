import Septic.MonodromyPullback

/-! Записка 53. §3. Замкнутость рациональных обратных образов с кривой через тождество на двух дифференцированиях. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}

noncomputable abbrev ev (p : Derivation k X X) := p.liftKaehlerDifferential

def Closed (ω : Ω[X⁄k]) : Prop :=
  ∀ p q : Derivation k X X, ev ⁅p,q⁆ ω = p (ev q ω) - q (ev p ω)

theorem Closed.add (ha : Closed ω) (hb : Closed η) : Closed (ω+η) := by
  intro p q
  rw [map_add,ha,hb,map_add,map_add,map_add,map_add]
  abel

theorem Closed.sub (ha : Closed ω) (hb : Closed η) : Closed (ω-η) := by
  intro p q
  rw [map_sub,ha,hb,map_sub,map_sub,map_sub,map_sub]
  abel

theorem Closed.smul (ha : Closed ω) (c : k) : Closed (c • ω) := by
  intro p q
  have hs (r : Derivation k X X) : ev r (c • ω) = c • ev r ω :=
    ((ev r).restrictScalars k).map_smul c ω
  rw [hs,hs,hs,ha,smul_sub,Derivation.map_smul,Derivation.map_smul]

theorem differential_pull [CharZero M] (h : CurveField k M) (hd : d s ≠ 0)
    (u : M →ₐ[k] X) (b : M) (p : Derivation k X X) :
    p (u b) = u (d b/d s) * p (u s) := by
  have he : D k M b = (d b/d s) • D k M s := by
    apply dual_injective h hd
    rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,div_mul_cancel₀ _ hd]
  letI : Algebra M X := u.toRingHom.toAlgebra
  letI : IsScalarTower k M X := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  have hh := congrArg (KaehlerDifferential.map k k M X) he
  rw [map_smul,map_D,map_D,← IsScalarTower.algebraMap_smul X (d b/d s)] at hh
  have hh' : D k X (u b) = u (d b/d s) • D k X (u s) := hh
  simpa only [map_smul,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D]
    using congrArg p.liftKaehlerDifferential hh'

theorem pull_closed [CharZero M] (h : CurveField k M) (hd : d s ≠ 0)
    (u : M →ₐ[k] X) (a : M) : Closed (pull d u s a) := by
  intro p q
  simp only [ev,pull,map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.commutator_apply,smul_eq_mul,Derivation.leibniz]
  rw [differential_pull h hd u (a / d s) p,differential_pull h hd u (a / d s) q]
  ring

end Septic.Monodromy
