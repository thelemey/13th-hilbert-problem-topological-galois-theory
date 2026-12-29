import Septic.MonodromyBasic
import Septic.MonodromyAction

/-! Записка 53. §3. Ограничение на общий слой инъективно на замкнутых формах с нулевым средним. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}

noncomputable def relative (N : IntermediateField k X) : Ω[X⁄k] →ₗ[k] Ω[X⁄N] :=
  (KaehlerDifferential.map k N X X).restrictScalars k

theorem horizontal_iff : Horizontal N ω ↔ relative N ω = 0 := by
  constructor
  · intro h
    apply (Module.forall_dual_apply_eq_zero_iff X _).mp
    intro f
    let L := f.comp (KaehlerDifferential.map k N X X)
    let p := L.compDer (D k X)
    have hv : Vertical N p := by
      intro a ha
      change f (KaehlerDifferential.map k N X X (D k X a)) = 0
      rw [map_D]
      change f (D N X (algebraMap N X (⟨a,ha⟩ : N))) = 0
      rw [Derivation.map_algebraMap,map_zero]
    have he : ev p = L := Derivation.liftKaehlerDifferential_unique _ _
      p.liftKaehlerDifferential_comp
    exact (LinearMap.congr_fun he ω).symm.trans (h p hv)
  · intro h p hp
    let q := overConstants p N hp
    have he : ev p = q.liftKaehlerDifferential.comp (KaehlerDifferential.map k N X X) := by
      apply Derivation.liftKaehlerDifferential_unique
      rw [Derivation.liftKaehlerDifferential_comp]
      apply Derivation.ext
      intro a
      change p a = q.liftKaehlerDifferential (KaehlerDifferential.map k N X X (D k X a))
      rw [map_D,Derivation.liftKaehlerDifferential_comp_D]
      rfl
    rw [he]
    change q.liftKaehlerDifferential (relative N ω) = 0
    rw [h,map_zero]

variable [CharZero X]
    (hr : algebraicClosure N X = ⊥) (hn : Algebra.trdeg k N = n)
include hr hn

theorem invariant_of_vertical_zero (hc : Closed ω) (h : relative N ω = 0)
    (τ : X ≃ₐ[k] X) (ht : ∀ a ∈ N, τ a = a) : push τ.toAlgHom ω = ω := by
  obtain ⟨a,b,rfl⟩ := basic (horizontal_iff.mpr h) hc hr hn
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [push_pure,AlgEquiv.coe_algHom,ht _ (a i).property,ht _ (b i).property]

variable {G : Type} [Group G] [Fintype G] (ρ : G →* (X ≃ₐ[k] X))
    (hf : ∀ g a, a ∈ N → ρ g a = a)
include hf

theorem relative_nt [CharZero k] (hc : Closed ω)
    (hm : ∑ g, push (ρ g).toAlgHom ω = 0) (h : relative N ω = 0) : ω = 0 := by
  rw [sum_congr rfl (fun g _ => invariant_of_vertical_zero hr hn hc h _ (hf g)),
    sum_const,card_univ,← Nat.cast_smul_eq_nsmul k] at hm
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have cancel {U : Type} [AddCommGroup U] [Module k U] (w : U)
      (hw : (Fintype.card G : k) • w = 0) : w = 0 :=
    (smul_eq_zero.mp hw).resolve_left hcard
  exact cancel ω hm

theorem relative_inj [CharZero k] (hc : Closed ω) (hc' : Closed η)
    (hm : ∑ g, push (ρ g).toAlgHom ω = 0) (hm' : ∑ g, push (ρ g).toAlgHom η = 0)
    (he : relative N ω = relative N η) : ω = η := by
  apply sub_eq_zero.mp
  apply relative_nt hr hn ρ hf (hc.sub hc')
  · simp only [map_sub,sum_sub_distrib,hm,hm',sub_self]
  · rw [map_sub,he,sub_self]

end Septic.Monodromy
