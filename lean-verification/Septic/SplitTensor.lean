import Septic.RegularTensor
import Mathlib.RingTheory.TensorProduct.Pi

/-! Записка 39, §3. Разложение конечной сепарабельной алгебры поля
после расширения скаляров. Построение через интерполяцию на вложениях. -/
namespace Septic
open Module
open scoped TensorProduct

variable {K : Type} [Field K]

theorem finite_interpolation {ι : Type} [Fintype ι] {R : Type} [CommRing R]
    [Algebra K R] (f : R →ₐ[K] (ι → K))
    (h : ∀ i j : ι, i ≠ j → ∃ r : R, f r i ≠ f r j) : Function.Surjective f := by
  classical
  have hex (i j : ι) : ∃ r : R, f r i = 1 ∧ (i ≠ j → f r j = 0) := by
    by_cases he : i = j
    · exact ⟨1,by simp,fun hn => (hn he).elim⟩
    obtain ⟨x,hx⟩ := h i j he
    refine ⟨(f x i - f x j)⁻¹ • (x - algebraMap K R (f x j)),?_,fun _ => ?_⟩
    · rw [map_smul,map_sub,f.commutes]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hx)
    · rw [map_smul,map_sub,f.commutes]
      exact show _ * (f x j - f x j) = 0 by rw [sub_self,mul_zero]
  choose r hr hz using hex
  intro y
  refine ⟨∑ i, y i • ∏ j, r i j,?_⟩
  ext i
  simp only [map_sum,map_smul,map_prod,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.prod_apply]
  rw [Finset.sum_eq_single i]
  · simp [hr]
  · intro j _ hj
    rw [Finset.prod_eq_zero (f := fun c => f (r j c) i) (Finset.mem_univ i) (hz j i hj),mul_zero]
  · simp

variable {C B : Type} [Field C] [Field B] [Algebra C K] [Algebra C B]

noncomputable def tensorCoordinates {ι : Type} (σ : ι → B →ₐ[C] K) :
    K ⊗[C] B →ₐ[K] (ι → K) where
  toFun x i := tensorEval K (σ i) x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun _ => map_mul _ x y
  map_add' x y := funext fun _ => map_add _ x y
  commutes' a := funext fun _ => AlgHom.commutes _ a

theorem tensorCoordinates_surjective {ι : Type} [Fintype ι]
    (σ : ι ↪ (B →ₐ[C] K)) : Function.Surjective (tensorCoordinates σ) := by
  apply finite_interpolation
  intro i j hij
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp (σ.injective.ne hij)
  refine ⟨1 ⊗ₜ[C] x,?_⟩
  change (1 : K) * σ i x ≠ 1 * σ j x
  rwa [one_mul,one_mul]

variable [FiniteDimensional C B] [Algebra.IsSeparable C B]

theorem split_tensor (K : Type) [Field K] [Algebra C K] [IsAlgClosed K]
    {n : ℕ} (h : finrank C B = n) : Nonempty (K ⊗[C] B ≃ₐ[K] (Fin n → K)) := by
  classical
  let σ := (Fintype.equivFinOfCardEq ((AlgHom.card C B K).trans h)).symm.toEmbedding
  have he : finrank K (K ⊗[C] B) = finrank K (Fin n → K) := by
    rw [finrank_baseChange,finrank_pi,Fintype.card_fin,h]
  have hs := tensorCoordinates_surjective σ
  exact ⟨AlgEquiv.ofBijective (tensorCoordinates σ)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (tensorCoordinates σ).toLinearMap) he).mpr hs,hs⟩⟩

open Algebra.TensorProduct in
theorem split_after_descent {E A : Type} [CommRing E] [CommRing A]
    [Algebra C E] [Algebra C A] [Algebra E A] [IsScalarTower C E A]
    (K : Type) [Field K] [Algebra C K] [IsAlgClosed K] {n : ℕ}
    (h : finrank C B = n) (t : E ⊗[C] B ≃ₐ[E] A) :
    ∃ e : A ⊗[C] K ≃ₐ[C] (Fin n → E ⊗[C] K),
      ∀ a : E, ∀ b : K, e (algebraMap E A a ⊗ₜ[C] b) = fun _ => a ⊗ₜ[C] b := by
  obtain ⟨σ⟩ := split_tensor K h
  let u := (Algebra.TensorProduct.comm C B K).trans (σ.restrictScalars C)
  let v := Algebra.TensorProduct.congr (t.symm.restrictScalars C) (AlgEquiv.refl : K ≃ₐ[C] K)
  let w := Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[C] E) u
  refine ⟨v.trans ((Algebra.TensorProduct.assoc C C E B K).trans
    (w.trans (piRight C C E (fun _ : Fin n => K)))),?_⟩
  intro a b
  have ht : t.symm (algebraMap E A a) = a ⊗ₜ[C] (1 : B) :=
    t.symm.commutes a
  have hu : u (1 ⊗ₜ[C] b) = fun _ => b := σ.commutes b
  change piRight C C E (fun _ : Fin n => K) (w (Algebra.TensorProduct.assoc C C E B K
    (t.symm (algebraMap E A a) ⊗ₜ[C] b))) = _
  rw [ht,assoc_tmul]
  change piRight C C E (fun _ : Fin n => K) (a ⊗ₜ[C] u (1 ⊗ₜ[C] b)) = _
  rw [hu]
  rfl

end Septic
