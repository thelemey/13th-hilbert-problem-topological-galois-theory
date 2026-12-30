import Septic.PlacesRegularBasis
import Septic.PlacesRationalAction
import Septic.PlacesExtendUnits

/-! Записка 59. §5. Дискретность нормирования после алгебраического расширения констант и симметрии на всём композите. -/
namespace Septic.Places
open IntermediateField HasseWitt Torus
open scoped Classical IntermediateField
variable {C k M Ω : Type} [Field C] [Field k] [Field M] [Field Ω] [Algebra C M]
    [Algebra C k] [Algebra k Ω] [Algebra M Ω] [CharZero C] [Algebra.IsAlgebraic C k]
    {V : ValuationSubring Ω} {t : Ω}

set_option maxHeartbeats 800000 in
theorem regular_place (j : M →+* Resid V)
    (hj : ∀ a, Reduces V (algebraMap M Ω a) (j a))
    (hc : algebraicClosure C M = ⊥)
    (hr : ∀ a, Reduces V (algebraMap k Ω (algebraMap C k a)) (j (algebraMap C M a)))
    (hs : ∀ a, algebraMap k Ω (algebraMap C k a) ∈ generated M ![t])
    (ht : adjoin (generated M ![t]) (Set.range (algebraMap k Ω)) = ⊤)
    (hn : t ≠ 0) (hz : Reduces V t 0) :
    ConstantUnits k V ∧ CyclicOn V t Set.univ ∧
    ∀ σ : Ω ≃+* Ω, StableCoefficients M σ → σ t = t →
      (∀ a, σ (algebraMap k Ω a) = algebraMap k Ω a) →
        ∀ x, V.valuation (σ x) = V.valuation x := by
  let H := generated M ![t]
  letI : Algebra C Ω := ((algebraMap k Ω).comp (algebraMap C k)).toAlgebra
  letI : IsScalarTower C k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i := IsScalarTower.toAlgHom C k Ω
  letI : Algebra C H := ((algebraMap C Ω).codRestrict H.toSubring hs).toAlgebra
  letI : IsScalarTower C H Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := j.toAlgebra
  letI : Algebra C (Resid V) := (j.comp (algebraMap C M)).toAlgebra
  letI : IsScalarTower C M (Resid V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ψ,hψ,hp⟩ := extend_reduction (j.comp (algebraMap C M)) hr
  let r : k →ₐ[C] Resid V := ⟨ψ,hp⟩
  have he : ∀ a, Reduces V (i a) (r a) := hψ
  have hm : BaseResidue H M V := rational_residue (k:=M) hj
    (single_nonzero hn) (single_injective hn hz)
  have hu : ConstantUnits M V := constants_unit (j:=j) hj
  refine ⟨extend_units (j.comp (algebraMap C M)) hr,?_,?_⟩
  · refine regular_cyclic (H:=H) (i:=i) (r:=r) hm hc ht he ?_
    rintro _ ⟨a,rfl⟩ ha
    exact rational_cyclic hu hn hz a.val a.property ha
  intro σ ha hb hd
  exact regular_preserved (H:=H) (i:=i) (r:=r) hm hc ht he σ hd (coeff_stable hu hn hz ha hb)

end Septic.Places
