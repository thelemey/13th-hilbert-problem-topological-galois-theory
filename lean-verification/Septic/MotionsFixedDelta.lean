import Septic.MotionsFixedPsi
import Septic.MotionsDeltaProduct

/-! Записка 61. §5. От неподвижности минимального многочлена к неподвижности всех коэффициентов Δ над M. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem Family.fixed_delta [CharZero M] (h : Family k n m f)
    (hp : 0 < P.natDegree) (ho : flow D n f P = 0) : diff D (branchDelta n f P) = 0 := by
  obtain ⟨Ω,_,_,_,z,hz,hd⟩ := curve_variable M
  letI : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap M Ω).injective
  let t := aeval z f / z^n
  let K := M⟮t⟯
  obtain ⟨d,δ,he,hδ,hzero,hψ⟩ := h.fixed_psi hz hd hp ho
  have ht := (h.pencil_generic hz).1
  obtain ⟨x,hx⟩ := h.enumerate_pencil ht
  have hs : diff δ (factorPoly (fun i => aeval (x i) P)) = 0 := by
    rw [← h.specialize_psi ht hx,← map_psiAt,lift_coefficients (D:=d) hδ,hψ,Polynomial.map_zero]
  have hv : δ t = 0 := (hδ (AdjoinSimple.gen M t)).trans (by rw [hzero,map_zero])
  have hm : ExtendsDerivation D δ := by
    intro a
    rw [IsScalarTower.algebraMap_apply M K Ω,hδ,he,← IsScalarTower.algebraMap_apply]
  have hu : δ (1-t)⁻¹ = 0 := by
    rw [δ.leibniz_inv,map_sub,Derivation.map_one_eq_zero,hv,sub_zero,smul_zero]
  have ht' : Transcendental M (1-t)⁻¹ := by
    intro ha
    apply h.first_transcendental hz
    simpa only [inv_inv,sub_sub_cancel] using (isAlgebraic_one (R:=M) (A:=Ω)).sub ha.inv
  apply transcendental_iff_injective.mp ht'
  rw [map_zero,← diff_parameter hm hu,h.specialize_delta ht hx]
  exact fixed_squareDelta hs

end Septic.Motions
