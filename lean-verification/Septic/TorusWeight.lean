import Septic.TorusFlips
import Septic.UnorderedField

/-! Записка 57. §§2,4. Коэффициенты общего уравнения с дополнительным инвариантом и их перенос. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

open Polynomial

/-- Дополнительная функция упорядоченных корней. В двух приложениях это
нуль и определитель Вандермонда. -/
structure Weight (n : ℕ) where
  eval : {M : Type} → [Field M] → (Fin n → M) → M
  natural : ∀ {M N : Type} [Field M] [Field N] (f : M →+* N) (z : Fin n → M),
    f (eval z) = eval (f ∘ z)

def trivialWeight (n : ℕ) : Weight n where
  eval _ := 0
  natural _ _ := map_zero _

variable {W : Weight n} {M : Type} [Field M] [Algebra k M]

def Weight.base (W : Weight n) (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :=
  unorderedField k x ⊔ k⟮W.eval x⟯

theorem trivial_base (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    (trivialWeight n).base k x = unorderedField k x := by
  apply sup_eq_left.mpr
  exact adjoin_simple_le_iff.mpr (zero_mem _)

theorem Weight.base_map (W : Weight n) (j : Ω →ₐ[k] M) (x : Fin n → Ω) :
    (W.base k x).map j = W.base k (j ∘ x) := by
  unfold base unorderedField
  rw [IntermediateField.map_sup,adjoin_map,adjoin_map,Set.image_singleton,
    ← Set.range_comp,show j (W.eval x) = W.eval (j ∘ x) from W.natural j.toRingHom x]
  have he : j ∘ (pointsPolynomial univ x).coeff = (pointsPolynomial univ (j ∘ x)).coeff := by
    funext d
    rw [← show (pointsPolynomial univ x).map j.toRingHom =
      pointsPolynomial univ (j ∘ x) from points_map _ _,coeff_map]
    rfl
  rw [he]

theorem Weight.base_le (W : Weight n) (k : Type) [Field k] [Algebra k Ω] (x : Fin n → Ω) :
    W.base k x ≤ generated k x := by
  apply sup_le
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact points_coeff_mem (fun j => (inside k x j).property) i
  apply adjoin_simple_le_iff.mpr
  have he : (W.eval (inside k x)).val = W.eval x :=
    W.natural (generated k x).val.toRingHom (inside k x)
  exact he ▸ (W.eval (inside k x)).property

theorem Weight.root_image (W : Weight n) (x : Fin n → Ω)
    (τ : Ω ≃ₐ[W.base k x] Ω) (i : Fin n) : ∃ j, τ (x i) = x j := by
  let f := τ.toRingEquiv.toRingHom
  have hp : pointsPolynomial univ (f ∘ x) = pointsPolynomial univ x := by
    rw [← points_map]
    ext d
    rw [coeff_map]
    have hm : (pointsPolynomial univ x).coeff d ∈ unorderedField k x :=
      subset_adjoin k _ (Set.mem_range_self d)
    exact τ.commutes (⟨_,(show unorderedField k x ≤ W.base k x from le_sup_left) hm⟩ : W.base k x)
  have he : (pointsPolynomial univ x).eval (τ (x i)) = 0 := by
    rw [← hp,pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ i) (by rw [eval_sub,eval_X,eval_C];exact sub_self _)
  simpa only [pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,mem_univ,
    true_and,sub_eq_zero] using he

end Septic.Torus
