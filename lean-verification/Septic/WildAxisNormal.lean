import Septic.WildAxis
import Septic.Simple

/-! Записка 56. §5. Нормальность геометрической подгруппы чётных перестановок при фиксации a и b. -/
namespace Septic.Wild
open Equiv IntermediateField HasseWitt
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {a b c : Ω} {x : Label → Ω} (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg K Ω = 3)

theorem preserve_pair (σ : Ω ≃ₐ[K] Ω) (ha : σ a = a) (hb : σ b = b)
    {z : Ω} (hz : z ∈ pairBase K a b) : σ z ∈ pairBase K a b := by
  let B := K⟮a,b⟯
  have he : σ.toAlgHom.comp B.val = B.val := by
    apply adjoin_algHom_ext K
    rintro u (hu | hu)
    · change σ u = u
      rw [hu,ha]
    change σ u = u
    rw [Set.mem_singleton_iff.mp hu,hb]
  let r : Ω ≃ₐ[B] Ω := AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) (fun u => DFunLike.congr_fun he u)
  exact pair_algebraic.mpr ((pair_algebraic.mp hz).algHom r.toAlgHom)

theorem conjugate_axis {g r : Perm Label}
    (hg : g ∈ motions K a b c x) (hr : r ∈ motions (pairBase K a b) a b c x) :
    g*r*g⁻¹ ∈ motions (pairBase K a b) a b c x := by
  obtain ⟨σ,⟨ha,hb,hc⟩,hs⟩ := hg
  obtain ⟨τ,⟨ta,tb,tc⟩,ht⟩ := hr
  let F := pairBase K a b
  let e := (σ.symm.toRingEquiv.trans τ.toRingEquiv).trans σ.toRingEquiv
  have ha' := σ.symm_apply_eq.mpr ha.symm
  have hb' := σ.symm_apply_eq.mpr hb.symm
  have hc' := σ.symm_apply_eq.mpr hc.symm
  have hf (d : F) : e (algebraMap F Ω d) = algebraMap F Ω d := by
    change σ (τ (σ.symm d.val)) = d.val
    have hh : τ (σ.symm d.val) = σ.symm d.val :=
      τ.commutes (⟨_,preserve_pair σ.symm ha' hb' d.property⟩ : F)
    rw [hh,σ.apply_symm_apply]
  refine ⟨AlgEquiv.ofRingEquiv hf,?_,?_⟩
  · change σ (τ (σ.symm a)) = a ∧ σ (τ (σ.symm b)) = b ∧ σ (τ (σ.symm c)) = c
    rw [ha',hb',hc',ta,tb,tc,ha,hb,hc]
    exact ⟨rfl,rfl,rfl⟩
  intro i
  have he' : σ.symm (x i) = x (g⁻¹ i) := by rw [σ.symm_apply_eq,hs,Perm.apply_inv_self]
  change σ (τ (σ.symm (x i))) = _
  rw [he',ht,hs]
  rfl

variable [CharZero Ω] [IsAlgClosed Ω]
include hi hx ht

theorem axis_normal :
    ((motions (pairBase K a b) a b c x).comap (alternatingGroup Label).subtype).Normal := by
  constructor
  intro r hr g
  exact conjugate_axis (even_motion hi hx ht g.property) hr

end Septic.Wild
