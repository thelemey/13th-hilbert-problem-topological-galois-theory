import Septic.WildTwist

/-! Записка 56. §3. Полулинейность переноса, голоморфные формы и ядро Картье. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical WithZero KaehlerDifferential
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (e : L ≃+* K) (θ : k ≃+* k)
    (he : ∀ a, e (algebraMap k L a) = algebraMap k K (θ a))
variable [CharP L 17] [CharP K 17] [IsAlgClosed k]
    (h : CurveField k K) (H : CurveField k L)
    {T : Ω[L⁄k] →+ Ω[K⁄k]} (ht : ∀ x y : L, T (x • D k L y) = e x • D k K (e y))

include ht

omit [CharP K 17] in
include H in
theorem twist_smul (x : L) (ω : Ω[L⁄k]) : T (x • ω) = e x • T ω := by
  obtain ⟨t,hu⟩ := has_coordinate H
  obtain ⟨d,hd⟩ := normalized_derivation H hu
  rw [normalized_evaluation H hd ω,smul_smul,ht,ht,map_mul,smul_smul]

omit [CharP K 17] in
include H in
theorem twist_inverse {S : Ω[K⁄k] →+ Ω[L⁄k]}
    (hs : ∀ x y : K, S (x • D k K y) = e.symm x • D k L (e.symm y)) :
    Function.LeftInverse S T := by
  obtain ⟨t,hu⟩ := has_coordinate H
  obtain ⟨d,hd⟩ := normalized_derivation H hu
  intro ω
  rw [normalized_evaluation H hd ω,ht,hs,e.symm_apply_apply,e.symm_apply_apply]

omit [CharP K 17] [CharP L 17] [IsAlgClosed k] in
theorem twist_exact {ω : Ω[L⁄k]} (hw : Exact ω) : Exact (T ω) := by
  obtain ⟨y,rfl⟩ := hw
  exact ⟨e y,by simpa only [one_smul,map_one] using (ht 1 y).symm⟩

include h H he

theorem twist_regular {ω : Ω[L⁄k]} (hw : Holomorphic ω) : Holomorphic (T ω) := by
  intro δ v hv
  let w := v.comap e.toRingHom
  have hw' : CurvePlace k w := by
    refine ⟨hv.1.comp e.surjective,fun a => ?_⟩
    change v (e (algebraMap k L a)) ≤ 1
    rw [he]
    exact hv.2 _
  let t := localParameter w
  obtain ⟨d,hd⟩ := normalized_derivation H (uniformizer_outside k hw'.parameter)
  have hc : w (d.liftKaehlerDifferential ω) ≤ w (d (localParameter w)) := hw d w hw'
  rw [hd,map_one] at hc
  rw [normalized_evaluation H hd ω,ht,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul]
  exact val_mul_bound hc (local_bound h hv hv.parameter δ (x:=e t) hw'.parameter.small.le)

theorem twist_kernel {ω : Ω[L⁄k]} (hw : ω ∈ kernelSpace k L) : T ω ∈ kernelSpace k K := by
  obtain ⟨hr,hx⟩ := kernel_mem.mp hw
  exact kernel_mem.mpr ⟨twist_regular e θ he h H ht hr,twist_exact e ht hx⟩

end Septic.Wild
