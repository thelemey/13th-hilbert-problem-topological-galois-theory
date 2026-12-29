import Septic.FormsExt
import Septic.CurveSupport

/-! Записка 53. Обратный образ рационального дифференциала в модуле Кэлера поля произвольной размерности. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}

noncomputable def pull (d : Derivation k M M) (u : M →ₐ[k] X) (s a : M) : Ω[X⁄k] :=
  u (a / d s) • D k X (u s)

theorem diff_ne [CharZero X] {z : X} (hz : Transcendental k z) : D k X z ≠ 0 := by
  have hl := (wedge_ne_iff_linear k ![z]).mp
    ((wedge_ne_iff_independent k _).mpr (algebraicIndependent_iff_transcendental.mpr hz))
  exact hl.ne_zero 0

theorem pull_ne [CharZero X] (u : M →ₐ[k] X) (hs : Transcendental k s) (hd : d s ≠ 0)
    (ha : a ≠ 0) : pull d u s a ≠ 0 := by
  exact smul_ne_zero ((map_ne_zero_iff u u.injective).mpr (div_ne_zero ha hd))
    (diff_ne fun he => hs ((isAlgebraic_algHom_iff u u.injective).mp he))

theorem dual_injective [CharZero M] (h : CurveField k M) (hd : d s ≠ 0) :
    Function.Injective d.liftKaehlerDifferential := by
  obtain ⟨x,hx⟩ := finite_coordinates (n:=1) (show Algebra.trdeg k M = (1:ℕ) by
    simpa using h.trdeg)
  obtain ⟨B,hB⟩ := differential_basis hx
  have he (z : Ω[M⁄k]) : B.repr z 0 • B 0 = z := by simpa using B.sum_repr z
  have hn : d.liftKaehlerDifferential (B 0) ≠ 0 := by
    intro hz
    apply hd
    rw [← Derivation.liftKaehlerDifferential_comp_D,← he (D k M s),map_smul,hz,smul_zero]
  intro p q hp
  rw [← he p,← he q,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hp
  exact (he p).symm.trans (by rw [mul_right_cancel₀ hn hp,he])

theorem pull_change [CharZero M] (h : CurveField k M) (u : M →ₐ[k] X)
    (hs : d s ≠ 0) (ht : d t ≠ 0) (a : M) : pull d u s a = pull d u t a := by
  have he : (a/d s) • D k M s = (a/d t) • D k M t := by
    apply dual_injective h hs
    rw [map_smul,map_smul,Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,smul_eq_mul,
      div_mul_cancel₀ _ hs,div_mul_cancel₀ _ ht]
  letI : Algebra M X := u.toRingHom.toAlgebra
  letI : IsScalarTower k M X := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  have hh := congrArg (KaehlerDifferential.map k k M X) he
  rw [map_smul,map_smul,map_D,map_D,← IsScalarTower.algebraMap_smul X (a/d s),
    ← IsScalarTower.algebraMap_smul X (a/d t)] at hh
  exact hh

end Septic.Monodromy
