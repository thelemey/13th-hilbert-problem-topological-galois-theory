import Septic.MotionsMatrixAutomorphism
import Septic.MotionsPowerMotion
import Septic.MotionsFullImage

/-! Записка 61. §6. Действие на общем прообразе с фиксацией алгебраического замыкания констант с матрицей. -/
namespace Septic.Motions
open Finset Polynomial IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L]
    [Algebra L M] [Algebra k M] [IsScalarTower k L M] {d n e m : ℕ}
    {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))} {f : L[X]}
    {T : Finset (MvPolynomial (Fin n) k)} {B : Finset (MvPolynomial T k)}
    {U : Fin (d+1) → Fin n → L} {A : Fin d × T → M}
    {x : Fin n → L} {z : Fin d → M} {l b : Fin n} {p : T}
variable {K : Type} [Field K] [Algebra k K] [Algebra K M] [IsScalarTower k K M]
variable [Algebra K L] [IsScalarTower k K L] [IsScalarTower K L M]

set_option maxHeartbeats 900000 in
theorem QuotientModel.ambient_power [Infinite k] [CharZero M] [IsAlgClosed M] [IsAlgClosed K]
    (h : QuotientModel G i e T B)
    (hi : Function.Injective x)
    (hl : d+1+1 < n)
    (ha : AlgebraicIndependent L A) (hz : PlaneCut (powerPlane d x) A (Fin.cons 1 z))
    (hy : FullImage K (combination (powerPlane d x) (Fin.cons 1 z)))
    (u : L ≃ₐ[K] L) {g : G} (hu : ∀ l, u (x l) = x (g.val l)) :
    ∃ τ : M ≃+* M,
      (∀ a : L, τ (algebraMap L M a) = algebraMap L M (u a)) ∧
      (∀ j, τ (z j) = z j) ∧ ∀ b : M, IsAlgebraic (cutBase K A) b → τ b = b := by
  let N := cutPoint L A z
  letI : Algebra k N := ((algebraMap L N).comp (algebraMap k L)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=k) (S:=L) (A:=N) fun _ => rfl
  letI : Algebra K N := ((algebraMap L N).comp (algebraMap K L)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=L) (A:=N) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=L) (S:=N) (A:=M) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=N) (A:=M) fun a => by
    rw [IsScalarTower.algebraMap_apply K L N,← IsScalarTower.algebraMap_apply L N M,
      ← IsScalarTower.algebraMap_apply K L M]
  obtain ⟨σ,hs,ht,hv⟩ := h.power_motion (g:=g) hi (by omega) ha hz (u.restrictScalars k) hu
  have hd : d+1 < n := by omega
  obtain ⟨hc,p,hp⟩ := (normalized_cuts (h.plane_free (powerPlane_independent hi hd))).mpr
    ((planeCut_iff _).mp hz)
  have he := h.full_image hi hd hy hp
  have hrk : #(Fin d) + 1 ≤ imageDimension K (fun q => MvPolynomial.aeval z
      (chartForms (planeForms (powerPlane d x) T) 1 q)) p := by
    apply le_trans _ he
    rw [mk_fin]
    exact_mod_cast (show d+1 ≤ n-2 by omega)
  have hs' (a : K) : σ.toRingEquiv (algebraMap K N a) = algebraMap K N a := by
    rw [IsScalarTower.algebraMap_apply K L N]
    exact (hs _).trans (congrArg (algebraMap L N) (u.commutes a))
  let σ' : N ≃ₐ[K] N := AlgEquiv.ofRingEquiv hs'
  obtain ⟨τ,hτ,hh⟩ := (hc.cut_domain hp ha hrk).automorphism (Ω:=M) σ' hv
  refine ⟨τ,fun a => ?_,fun j => ?_,hh⟩
  · rw [IsScalarTower.algebraMap_apply L N M,hτ,IsScalarTower.algebraMap_apply L N M (u a)]
    exact congrArg (algebraMap N M) (hs a)
  exact (hτ (cutCoords L A z j)).trans (congrArg (algebraMap N M) (ht j))

end Septic.Motions
