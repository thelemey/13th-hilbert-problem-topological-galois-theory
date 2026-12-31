import Septic.CurveIndexLinearLength
import Septic.CurveIndexLinearTwist

/-! Записка 04. §7, лемма 4. Перенос уравнений сечения по произвольной матрице действия. -/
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
variable {C₀ : Type} [Field C₀] [Algebra C₀ E] [Algebra C₀ M] [IsScalarTower C₀ E M]
    {P : Ideal (MvPolynomial I C₀)} {V : Matrix I I E} {B : Matrix I I C₀}
    {σ : E ≃ₐ[C₀] E} {τ : M ≃ₐ[C₀] M} {v : Fin (d+1) × (Option I ⊕ Fin (d+1)) → C₀}

omit [DecidableEq I] in
theorem transport_cut (ha : A = algebraMap C₀ M ∘ v) (hx : x ∈ cutPoints P W q A)
    (hτ : ∀ a, τ (algebraMap E M a) = algebraMap E M (σ a))
    (hV : ∀ i j, σ (changeMatrix E W i j) =
      ∑ l, changeMatrix E W i l * algebraMap C₀ E (B l j))
    (hs : ∀ i, σ (algebraMap k E (q i)) = algebraMap k E (q i))
    (hb : ∀ z, z ∈ zeroLocus M P → changeMatrix M B *ᵥ z ∈ zeroLocus M P) :
    changeMatrix M B *ᵥ (τ ∘ x) ∈ cutPoints P W q A := by
  constructor
  · apply hb
    intro p hp
    exact (comp_aeval_apply x τ.toAlgHom p).symm.trans
      (by rw [show aeval x p = 0 from (mem_zeroLocus_iff.mp hx.1) p hp,map_zero])
  have he := transport_vector hτ hV x
  have hw : changeMatrix M (changeMatrix E W) = changeMatrix M W := by
    ext i j
    exact (IsScalarTower.algebraMap_apply k E M _).symm
  rw [hw] at he
  have hl (l) : τ (aeval x (cutForms W q l)) =
      aeval (changeMatrix M B *ᵥ (τ ∘ x)) (cutForms W q l) := by
    rcases l with (_|i)|j
    · simp [cutForms]
    · rw [cut_eval,cut_eval]
      exact congrFun he i
    change τ (aeval x (C (q j))) = aeval _ (C (q j))
    rw [aeval_C,aeval_C,IsScalarTower.algebraMap_apply k E M,hτ,hs]
  have hc (p) : τ (A p) = A p := by
    rw [ha,Function.comp_apply]
    exact τ.commutes _
  intro i
  simpa only [map_sum,map_mul,hc,hl,map_zero] using congrArg τ (hx.2 i)

end Septic.CurveIndex
