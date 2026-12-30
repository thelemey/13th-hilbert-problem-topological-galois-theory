import Septic.DiscriminantConstant
import Septic.MotionsConstantParameter
import Septic.MotionsAmbient
import Septic.MotionsLiftMotion
import Septic.MotionsPsi

/-! Записка 61. §5. Минимальность Ψ исключает ненулевую производную меньшей степени. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}
variable [Algebra k Ω] [IsScalarTower k M Ω] [CharZero M] [IsAlgClosed Ω]

theorem Family.fixed_psi (h : Family k n m f) (hz : Transcendental M z)
    (hd : Algebra.trdeg M Ω = 1) (hp : 0 < P.natDegree) (ho : flow D n f P = 0) :
    let t := aeval z f / z^n
    let K := M⟮t⟯
    ∃ (d : Derivation k K K) (δ : Derivation k Ω Ω),
      (∀ a, d (algebraMap M K a) = algebraMap M K (D a)) ∧
      (∀ a, δ (algebraMap K Ω a) = algebraMap K Ω (d a)) ∧
      d (AdjoinSimple.gen M t) = 0 ∧ diff d (psiAt n f P t) = 0 := by
  intro t K
  have ht := h.first_transcendental hz
  letI : Algebra.IsAlgebraic K Ω := over_parameter ht hd
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap M K).injective
  letI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨d,hzero,he⟩ := constant_parameter ht D
  obtain ⟨δ,hδ⟩ := extend_algebraic (M:=Ω) d
  refine ⟨d,δ,he,hδ,hzero,?_⟩
  have hv : δ t = 0 := (hδ (AdjoinSimple.gen M t)).trans (by rw [hzero,map_zero])
  have hm (a : M) : δ (algebraMap M Ω a) = algebraMap M Ω (D a) := by
    rw [IsScalarTower.algebraMap_apply M K Ω,hδ,he,← IsScalarTower.algebraMap_apply]
  have hi := (Algebra.IsAlgebraic.isAlgebraic (R:=K) (aeval z P)).isIntegral
  rw [h.psi_minpoly hz hp]
  exact invariant_minpoly (D:=d) (d:=δ) hδ hi (h.fixed_image hm hz hv ho)

end Septic.Motions
