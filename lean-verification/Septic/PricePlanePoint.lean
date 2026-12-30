import Septic.PricePlaneTwist

/-! Записка 58. §§3–4. Точка на скрученной кривой над расширением степени не более 2r. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
namespace Plane
variable {R : G →* Module.End k (Space k)} {a b : Space k →ₗ[k] P} {u : Space k →ₗ[k] M}
variable {r : ℕ} {c : k} {w : Space k →ₗ[k] M}

open Polynomial

theorem on_line (j : P →ₐ[k] M) (a b : Space k →ₗ[k] P) (r : ℕ) (c : k) :
    ∃ q : M[X], Top q (r+r) (value r c (j.toLinearMap.comp b)) ∧
      ∀ t, eval t q = value r c (along j a b t) := by
  let L (i : Fin 3) := C (j (a (e k i))) + X * C (j (b (e k i)))
  refine ⟨form r (C (algebraMap k M c)) (L 0) (L 1) (L 2),
    form_top r _ (affine_top _ _) (affine_top _ _) (affine_top _ _),?_⟩
  intro t
  simp only [value,form,L,eval_add,eval_mul,eval_pow,eval_C,eval_X,along_apply]

theorem point [CharZero M] [IsAlgClosed M] [Finite G]
    (j : P →ₐ[k] M) (hu : Function.Injective ρ)
    (hr : 0 < r) (hf : Invariant M R r c) :
    ∃ (E : IntermediateField k M) (u : Space k →ₗ[k] M),
      base ρ j ≤ E ∧ 0 < extensionDegree (base ρ j) E ∧
      extensionDegree (base ρ j) E ≤ r+r ∧ u ≠ 0 ∧ value r c u = 0 ∧ Twisted ρ R j E u := by
  obtain ⟨a,b,ha,hb,hd⟩ := basis_pair hu R
  let F := base ρ j
  by_cases hz : value r c (j.toLinearMap.comp b) = 0
  · have he : extensionDegree F F = 1 := by
      have hh : adjoin F (F : Set M) = ⊥ := by
        apply eq_bot_iff.mpr
        exact adjoin_le_iff.mpr fun x hx => (⊥ : IntermediateField F M).algebraMap_mem
          (⟨x,hx⟩ : F)
      rw [extensionDegree,hh,IntermediateField.finrank_bot]
    refine ⟨F,j.toLinearMap.comp b,le_rfl,by rw [he];decide,by rw [he];omega,?_,hz,
      origin _ _ hb⟩
    intro ht
    have hh (v : Space k) : b v = 0 :=
      (map_eq_zero_iff j j.injective).mp (show (j.toLinearMap.comp b) v = 0 by rw [ht];rfl)
    exact hd (by rw [hh,hh,mul_zero,mul_zero])
  obtain ⟨q,hq,he⟩ := on_line j a b r c
  have hp : 0 < q.natDegree := by
    by_contra! h
    exact hz (hq.2.symm.trans (coeff_eq_zero_of_natDegree_lt (by omega)))
  have hs (σ : M ≃ₐ[F] M) (t : M) : σ (eval t q) = eval (σ t) q := by
    rw [he,he]
    exact along_value hu hf ha hb σ t
  obtain ⟨t,ht,ht',ht''⟩ := plane_root hs hp
  exact ⟨enlarge F t,along j a b t,le_enlarge _ _,ht',ht''.trans hq.1,along_ne hd,
    (he t).symm.trans ht,along_twisted ha hb (mem_enlarge F t)⟩

end Plane

end Septic.Price
