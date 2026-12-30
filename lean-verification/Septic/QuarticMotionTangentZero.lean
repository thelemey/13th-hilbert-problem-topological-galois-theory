import Septic.QuarticMotionPointQuartic

/-! Записка 62. §6. Нулевое ядро расширенного дифференциала в объемлющем пространстве. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {e : A →ₐ[K] K} {D : A →ₗ[K] K} {h : A}
open Finset
variable {X : Label → A}

open Polynomial


theorem AtPoint.moment_vanish (hd : AtPoint e D) (hx : ∀ i, e (X i) ≠ 0)
    (j : ℕ) (h : D (∑ i, X i ^ j) = 0) :
    (j : K) * (∑ i, D (X i) / e (X i) * e (X i) ^ j) = 0 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [map_sum] at h
    rw [← h,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hd.power,Nat.succ_sub_one,pow_succ]
    have he := div_mul_cancel₀ (D (X i)) (hx i)
    linear_combination ((j+1:ℕ):K) * e (X i) ^ j * he

theorem AtPoint.blocks_vanish [CharZero K] (hd : AtPoint e D)
    (hn : ∀ i, e (X i) ≠ 0) (hp : D (∏ i, X i) = 0)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → D (∑ i, X i ^ j) = 0)
    (hc : (univ.image (e ∘ X)).card = 4) : BlockSums (e ∘ X) (D ∘ X) := by
  have he : ∑ i, D (X i) / e (X i) = 0 := by
    rw [hd.product hn,map_prod] at hp
    exact (mul_eq_zero.mp hp).resolve_left (prod_ne_zero_iff.mpr fun i _ => hn i)
  have ht : BlockSums (e ∘ X) (fun i => D (X i) / e (X i)) := by
    apply block_moments
    intro j hj
    by_cases hz : j = 0
    · simpa only [hz,pow_zero,mul_one] using he
    exact (mul_eq_zero.mp (hd.moment_vanish hn j (hs j (by omega) (by omega)))).resolve_left
      (Nat.cast_ne_zero.mpr hz)
  simpa only [Function.comp_def,id_eq,div_mul_cancel₀ _ (hn _)] using ht.multiply id

theorem AtPoint.tangent_zero [CharZero K] (hd : AtPoint e D) {p : Fin 3 → A} {z : K}
    (hn : ∀ i, e (X i) ≠ 0) (hp : D (∏ i, X i) = 0)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → D (∑ i, X i ^ j) = 0)
    (hc : (univ.image (e ∘ X)).card = 4)
    (he : quartic (e (p 0)) (e (p 1)) (e (p 2)) = factor (e ∘ X) - C z)
    (hv : ∀ l, D (expression p (X l) - expression p (X 0)) = 0) :
    (∀ i, D (X i) = 0) ∧ ∀ l, D (p l) = 0 := by
  let d : Tangent (e ∘ X) := ⟨D ∘ X,tangent_iff.mpr (hd.blocks_vanish hn hp hs hc)⟩
  have hh (i : Label) : variations (e ∘ X) (quartic (e (p 0)) (e (p 1)) (e (p 2)))
      (d,D ∘ p,0) i = D (expression p (X 0)) := by
    rw [variations_value,add_zero]
    have hi := hv i
    rw [map_sub,sub_eq_zero,hd.expression_diff] at hi
    exact hi
  obtain ⟨hx,hu,_⟩ := variation_eq_constant he hc hh
  exact ⟨fun i => congrFun (congrArg Subtype.val hx) i,fun l => congrFun hu l⟩

end Septic.QuarticMotion
