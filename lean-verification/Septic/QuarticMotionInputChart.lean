import Septic.QuarticMotionDirectionChart
import Septic.QuarticMotionBlockSpecialization
import Septic.QuarticMotionPointEquations

/-! Записка 62. §8. Касательные векторы на входе над полем двух отношений. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {e : A →ₐ[K] K} {D : A →ₗ[K] K} {h : A}
open Finset
variable {X : Label → A}

open Finset
variable {M : Type} [Field M] {σ : K →+* M} {q : Label → K}
    {d : Label → M} {i j l : Label} {k : Type} [Field k] [Algebra k M]

theorem blocks_apply {y : Label → K} (σ : K →+* M) (h : BlockSums q y) :
    BlockSums (σ ∘ q) (σ ∘ y) := by
  intro a
  by_cases ha : ∃ t, σ t = a
  · obtain ⟨t,rfl⟩ := ha
    have he := congrArg σ (h t)
    rw [map_sum,map_zero] at he
    simpa only [Function.comp_apply,σ.injective.eq_iff] using he
  have he (m : Label) : σ (q m) ≠ a := fun e => ha ⟨q m,e⟩
  simp [he]

variable [CharZero K] [CharZero M]

theorem input_chart (hd : AtPoint e D) (hp : ∏ i, X i = -1)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ i, X i ^ j = 0)
    (hc : (univ.image (σ ∘ (e ∘ X))).card = 4)
    (hb : BlockSums (σ ∘ (e ∘ X)) d)
    (hi : d i ≠ 0) (hh : AlgebraicIndependent k ![d j / d i,d l / d i])
    (hi' : D (X i) = 0) (hj : D (X j) = 0) (hl : D (X l) = 0) :
    ∀ m, D (X m) = 0 := by
  have hc' : (univ.image (e ∘ X)).card = 4 := (four_map σ).symm.trans hc
  have he := blocks_apply σ (hd.blocks hp hs hc')
  have hu := direction_chart hc hb hi hh he
    (by change σ (D (X i)) = 0;rw [hi',map_zero])
    (by change σ (D (X j)) = 0;rw [hj,map_zero])
    (by change σ (D (X l)) = 0;rw [hl,map_zero])
  intro m
  exact σ.injective ((congrFun hu m).trans (map_zero σ).symm)

end Septic.QuarticMotion
