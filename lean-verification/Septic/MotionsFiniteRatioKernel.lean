import Septic.MotionsRatioGeneric
import Septic.MotionsRatioCritical
import Septic.MotionsFiniteZero
import Septic.MotionsAmbient
import Septic.MotionsConstantParameter

/-! Записка 61. §8. Инъективность линеаризации дроби через нули дискриминанта на критических слоях. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem Family.finite_ratio_kernel [CharZero M] [IsAlgClosed M] (h : Family k n m f)
    (hn : n.Prime) (hs : Distinct P Q) (hp : P.natDegree < n) (hq : Q.natDegree < n)
    (hfin : ∀ a ∈ fibers n f, eval a Q ≠ 0)
    (ho : flow D n f P * Q = P * flow D n f Q) : D = 0 := by
  obtain ⟨Ω,_,_,_,z,hz,hd⟩ := curve_variable M
  letI : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t := aeval z f / z^n
  let K := M⟮t⟯
  have ht := h.first_transcendental hz
  letI : Algebra.IsAlgebraic K Ω := over_parameter ht hd
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap M K).injective
  letI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d,hzero,he⟩ := constant_parameter ht D
  obtain ⟨δ,hδ⟩ := extend_algebraic (M:=Ω) d
  have hv : δ t = 0 := (hδ (AdjoinSimple.gen M t)).trans (by rw [hzero,map_zero])
  have hm : ExtendsDerivation D δ := by
    intro a
    rw [IsScalarTower.algebraMap_apply M K Ω,hδ,he,← IsScalarTower.algebraMap_apply]
  have hu : δ (1-t)⁻¹ = 0 := by
    rw [δ.leibniz_inv,map_sub,Derivation.map_one_eq_zero,hv,sub_zero,smul_zero]
  have ht' : Transcendental M (1-t)⁻¹ := by
    intro ha
    apply ht
    simpa only [inv_inv,sub_sub_cancel] using (isAlgebraic_one (R:=M) (A:=Ω)).sub ha.inv
  obtain ⟨b,hb,hb',hg,heq⟩ := h.ratio_generic hz hm hv hn hs hp hq ho
  apply h.detect_speed
  intro w hw
  by_cases hw' : target n f w = 1
  · rw [hw',Derivation.map_one_eq_zero]
  obtain ⟨ha,hc⟩ := h.ratio_critical hfin hw hw' P
  have hx := fixed_finite_zero hm ht' hu hb hb' hg heq ha hc
  have hy : D (1-((1-target n f w)⁻¹)⁻¹) = 0 := by
    rw [map_sub,Derivation.map_one_eq_zero,Derivation.leibniz_inv,hx,smul_zero,sub_zero]
  simpa only [inv_inv,sub_sub_cancel] using hy

end Septic.Motions
