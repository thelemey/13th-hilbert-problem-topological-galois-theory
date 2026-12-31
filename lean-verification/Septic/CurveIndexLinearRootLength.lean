import Septic.CurveIndexLinearRootOrbit
import Septic.CurveIndexLinearRootCone
import Septic.CurveIndexSurfaceOrbitLength

/-! Записка 04. §7, лемма 4. Степень поля общей точки над исходным полем равна степени цели. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {d : ℕ} {W : Matrix I I k} {q : Fin (d+1) → k} {x : I → M}
    {A : Fin (d+1) × (Option I ⊕ Fin (d+1)) → M}
variable {E : Type} [Field E] [Algebra E M] [Algebra k E] [IsScalarTower k E M]
    {a : Fin (d+1) × (Option I ⊕ Fin (d+1)) → E}
variable {C₀ F : Type} [Field C₀] [Field F] [Algebra C₀ E] [Algebra C₀ M] [IsScalarTower C₀ E M]
    [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {P : Ideal (MvPolynomial I C₀)} {δ : ℕ}
open Motions Cardinal
variable [Algebra F C₀] [IsScalarTower F C₀ M]
    {v : Fin (d+1) × (Option I ⊕ Fin (d+1)) → C₀}

omit [Algebra F k] [IsScalarTower F k M] [IsScalarTower F C₀ M] [DecidableEq I] in
theorem cut_stable (ha : A = algebraMap C₀ M ∘ v) (hx : x ∈ cutPoints P W q A)
    (σ : M ≃ₐ[E] M) : σ ∘ x ∈ cutPoints P W q A := by
  constructor
  · intro p hp
    exact (comp_aeval_apply x (σ.restrictScalars C₀).toAlgHom p).symm.trans
      (by rw [show aeval x p = 0 from (mem_zeroLocus_iff.mp hx.1) p hp,map_zero])
  have he (l) : σ (A l) = A l := by
    rw [ha,Function.comp_apply,IsScalarTower.algebraMap_apply C₀ E M]
    exact σ.commutes _
  have hu (p : MvPolynomial I k) : σ (aeval x p) = aeval (σ ∘ x) p :=
    comp_aeval_apply x (σ.restrictScalars k).toAlgHom p
  intro i
  simpa only [map_sum,map_mul,he,hu,map_zero] using congrArg σ (hx.2 i)

theorem resolved_degree [CharZero M] [IsAlgClosed C₀] [IsAlgClosed F] [IsAlgClosed M]
    (hp : P.IsPrime) (hd : BoundedCoordinates (d+1) (vanishingIdeal F (zeroLocus M P)))
    (hg : adjoin C₀ (Set.range (algebraMap k E)) = ⊤)
    (ht : IsTranscendenceBasis F v) (ha : A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hv : IsUnit W.det) (hq : AlgebraicIndependent F q)
    (hx : x ∈ cutPoints P W q A) (hn : 0 < Nat.card (cutPoints P W q A)) :
    Module.finrank E (adjoin E (Set.range x)) = Nat.card (cutPoints P W q A) := by
  letI : CharZero E := RingHom.charZero (algebraMap E M)
  exact (single_orbit hn (cut_stable (E:=E) ha hx)
    (fun _ hy => resolved_orbit hp hd hg ht ha hi hv hq hx hy)).2

end Septic.CurveIndex
