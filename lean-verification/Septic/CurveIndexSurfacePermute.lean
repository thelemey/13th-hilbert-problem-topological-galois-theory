import Septic.CurveIndexSurfaceFrame

/-! Записка 04. §7. Полулинейная перестановка координат аффинного сечения. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField MvPolynomial Cost Motions
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : Fin 3 → k}
    {V : Matrix (Fin 7) (Fin 7) k} {x : Fin 7 → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Fin 3 × FrameSlot → M} {A : FrameMatrix M}
variable {π : Equiv.Perm (Fin 7)} {τ : M ≃+* M}

omit [Algebra F k] [Algebra F M] [IsScalarTower F k M] in
theorem frame_permute (hτ : ∀ i j, τ (algebraMap k M (V i (π j))) = algebraMap k M (V i j))
    (hq : ∀ i, τ (algebraMap k M (q i)) = algebraMap k M (q i)) (x : Fin 7 → M)
    (l : FrameSlot) :
    τ (aeval x (frameForms V q l)) = aeval (τ ∘ x ∘ π) (frameForms V q l) := by
  rcases l with (_|(_|i))|l
  · simp [frameForms,chartForms]
  · simp [frameForms,chartForms,hq]
  · simp only [frameForms,Sum.elim_inl,chartForms,map_sum,map_mul,aeval_X,aeval_C]
    rw [← Equiv.sum_comp π (fun j => τ (algebraMap k M (V i j)) * τ (x j))]
    simp only [hτ,Function.comp_apply]
  simp [frameForms,hq]

omit [Algebra F k] [Algebra F M] [IsScalarTower F k M] in
theorem frame_transport (hτ : ∀ i j, τ (algebraMap k M (V i (π j))) = algebraMap k M (V i j))
    (hq : ∀ i, τ (algebraMap k M (q i)) = algebraMap k M (q i))
    (hb : ∀ p, τ (B p) = B p)
    (hx : x ∈ coneSolutions 4 (frameForms V q) B (.inl none)) :
    τ ∘ x ∘ π ∈ coneSolutions 4 (frameForms V q) B (.inl none) := by
  refine ⟨?_,by simp [frameForms,chartForms],?_⟩
  · intro i
    have hh := congrArg τ (hx.1 i)
    simpa only [map_sum,map_mul,map_zero,hb,frame_permute hτ hq x] using hh
  intro i
  have hh := congrArg τ (hx.2.2 i)
  rw [map_sum,map_zero] at hh
  simp only [map_pow] at hh
  exact (Equiv.sum_comp π (fun j => τ (x j) ^ (i.val+1))).trans hh

end Septic.CurveIndex
