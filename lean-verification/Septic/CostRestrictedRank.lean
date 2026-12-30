import Septic.CostRestrictedAction
import Septic.CostInertialRank

/-! Записка 60. §3. Ограничение нормирования, спуск инерции и ранг группы на устойчивом подполе. -/
namespace Septic.Cost
open Torus HasseWitt IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] {σ : U →* (Ω ≃ₐ[k] Ω)}
    {V : ValuationSubring Ω}

theorem restricted_units (hc : ConstantUnits k V) (D : IntermediateField k Ω)
    {W : ValuationSubring D} {j : Resid W →+* Resid V} (he : ExtendsPlace W V j) :
    ConstantUnits k W := by
  intro c hn
  have hh : V.valuation (algebraMap D Ω (algebraMap k D c)) = 1 := hc c hn
  let a := algebraMap k D c
  let b : V := ⟨algebraMap D Ω a,V.mem_of_valuation_le_one _ hh.le⟩
  have ha : Reduces V (algebraMap D Ω a) (IsLocalRing.residue V b) := ⟨b,rfl,rfl⟩
  obtain ⟨r,⟨u,hu,hr⟩,hj⟩ := he.preimage ha
  change W.valuation a = 1
  rw [← hu]
  apply (W.valuation_eq_one_iff u).mp
  apply (IsLocalRing.residue_ne_zero_iff_isUnit u).mp
  rw [hr]
  intro hz
  have hh' := (IsLocalRing.residue_ne_zero_iff_isUnit b).mpr ((V.valuation_eq_one_iff b).mpr hh)
  exact hh' (hj.symm.trans ((congrArg j hz).trans (map_zero j)))

theorem restricted_rank [Finite A] [CharZero k] [IsAlgClosed k]
    (hc : ConstantUnits k V) (hi : Inertial V σ)
    (hs : ∀ g, ∀ z ∈ D, σ g z ∈ D)
    (π : U →* A) (hp : Function.Surjective π)
    (hk : ∀ g, (∀ z ∈ D, σ g z = z) ↔ π g = 1) :
    (Group.rank A : Cardinal) ≤ Algebra.trdeg k D := by
  obtain ⟨τ,ht,hτ⟩ := restricted_action hs π hp hk
  obtain ⟨W,j,he⟩ := restrict_place D V
  apply inertial_rank ht (restricted_units hc D he)
  intro b z r hz
  obtain ⟨g,rfl⟩ := hp b
  apply he.descend
  change Reduces V (τ (π g) z).val (j r)
  rw [hτ]
  exact hi g _ _ (he.map hz)

end Septic.Cost
