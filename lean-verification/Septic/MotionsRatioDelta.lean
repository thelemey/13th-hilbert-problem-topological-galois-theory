import Septic.MotionsHomogeneous

/-! Записка 61. §8. Универсальные числитель и знаменатель Δ для произвольной дроби P/Q. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem top_symmetric (n : ℕ) (P Q : M[X]) :
    (topDelta (formalValues n P) (formalValues n Q)).IsSymmetric := by
  intro e
  change (MvPolynomial.rename e).toRingHom _ = _
  rw [map_topDelta]
  change topDelta (MvPolynomial.rename e ∘ formalValues n P)
    (MvPolynomial.rename e ∘ formalValues n Q) = _
  rw [rename_values,rename_values,permute_topDelta]

theorem bottom_symmetric (n : ℕ) (Q : M[X]) :
    (bottomDelta (formalValues n Q)).IsSymmetric := by
  intro e
  change (MvPolynomial.rename e).toRingHom _ = _
  rw [map_bottomDelta]
  change bottomDelta (MvPolynomial.rename e ∘ formalValues n Q) = _
  rw [rename_values,permute_bottomDelta]

noncomputable def deltaNum (n : ℕ) (f P Q : M[X]) : M[X] :=
  symmetricLift f (top_symmetric n P Q)

noncomputable def deltaDen (n : ℕ) (f Q : M[X]) : M[X] :=
  symmetricLift f (bottom_symmetric n Q)

theorem Family.delta_fraction (h : Family k n m f)
    (ht : t ≠ 1) (hx : Finset.univ.val.map x = (pencilPoly n f t).roots)
    (hq : ∀ i, aeval (x i) Q ≠ 0) (P : M[X]) :
    aeval (1-t)⁻¹ (deltaDen n f Q) ≠ 0 ∧
    aeval (1-t)⁻¹ (deltaNum n f P Q) = squareDelta (fun i => aeval (x i) P / aeval (x i) Q) *
      aeval (1-t)⁻¹ (deltaDen n f Q) := by
  have hd : aeval (1-t)⁻¹ (deltaDen n f Q) = bottomDelta (fun i => aeval (x i) Q) := by
    rw [deltaDen,specialize_symmetric _ (h.vieta_pencil ht hx)]
    change (MvPolynomial.aeval x).toRingHom _ = _
    rw [map_bottomDelta]
    change bottomDelta (MvPolynomial.aeval x ∘ formalValues n Q) = _
    rw [eval_values]
  rw [hd]
  refine ⟨bottom_ne hq,?_⟩
  rw [deltaNum,specialize_symmetric _ (h.vieta_pencil ht hx)]
  change (MvPolynomial.aeval x).toRingHom _ = _
  rw [map_topDelta]
  change topDelta (MvPolynomial.aeval x ∘ formalValues n P)
    (MvPolynomial.aeval x ∘ formalValues n Q) = _
  rw [eval_values,eval_values,top_factor _ _ hq]

end Septic.Motions
