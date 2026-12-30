import Septic.QuarticMotionCollisionChart
import Septic.QuarticMotionPlaneSubfield

/-! Записка 62. §9. Подполе рациональной плоскости из степенного расщепления в точках Σ. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}
open Finset
variable {i j : Label} [CharZero k] [CharZero M] [IsAlgClosed k]

set_option maxHeartbeats 1000000 in
theorem Setting.kummer_plane (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j)
    (hs : KummerAtPair ((septicField k a b z x).restrictScalars k) x i j) :
    ∃ (D : IntermediateField k (RationalPlane k)) (ρ : A7 →* (D ≃ₐ[k] D)),
      D.FG ∧ Algebra.trdeg k D = 2 ∧ Function.Injective ρ ∧
        Nonempty (outputField k x u v w ≃ₐ[k] D) := by
  obtain ⟨hg,hy⟩ := s.outputs hu hv hw
  obtain ⟨τ,hτ,_⟩ := faithful_ratios hg hy
  have ht : Algebra.trdeg k (outputField k x u v w) = 2 := by
    have hh := (s.rank_two hu hv hw hr).1
    unfold affRank at hh
    unfold outputField
    rw [← cast_rank,hh,Nat.cast_ofNat]
  obtain ⟨V,r,t,p,he,hl,σ,m,n,l,hx,H,_⟩ := s.theorem_seven_full hu hv hw hr hi
  let L := (septicField k a b z x).restrictScalars k
  letI : Algebra k (Resid V) := r.toAlgebra
  letI : FiniteDimensional L M := s.finite_stage
  have hc := hl.four
  rw [← image_image,card_image_of_injective _ r.injective] at hc
  obtain ⟨j⟩ := (hx.kummer s.labels H.input he hc hs).residue hl.base
  let f := j.comp σ
  let e := AlgEquiv.ofInjectiveField f
  refine ⟨f.fieldRange,e.autCongr.toMonoidHom.comp τ,?_,e.trdeg_eq.symm.trans ht,
    e.autCongr.injective.comp hτ,⟨e⟩⟩
  let y := normed (values x (quartic u v w)) 0 1
  rw [AlgHom.fieldRange_eq_map,← labelIn_generate k y,adjoin_map]
  exact fg_adjoin_of_finite ((Set.finite_range _).image f)

end Septic.QuarticMotion
