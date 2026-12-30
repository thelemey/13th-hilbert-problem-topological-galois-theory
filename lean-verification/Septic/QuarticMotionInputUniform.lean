import Septic.QuarticMotionInputChart
import Septic.QuarticMotionFiniteUniform

/-! Записка 62. §8. Один параметр раздувания и поле вычетов на размеченных корнях. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}
open Finset Polynomial
variable {X : Label → M} {p : Fin 3 → M} {t : Label → K} {b' : Fin 3 → K}
variable {d : Label → Resid V} {i j l : Label} {k : Type} [Field k] [Algebra k (Resid V)]

variable [CharZero K] [CharZero (Resid V)]

set_option maxHeartbeats 600000 in
theorem input_uniform (hbase : ∀ a : K, Reduces V (algebraMap K M a) (ρ a))
    (hx : ∀ m, Reduces V (X m) (ρ (t m)))
    (hp : ∏ m, X m = -1) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∑ m, X m ^ j = 0)
    (hc : (univ.image (ρ ∘ t)).card = 4) (hb : BlockSums (ρ ∘ t) d)
    (hi : d i ≠ 0) (hh : AlgebraicIndependent k ![d j / d i,d l / d i])
    (hn : X i - algebraMap K M (t i) ≠ 0)
    (hj : ∃ a : K, X j - algebraMap K M (t j) =
      algebraMap K M a * (X i - algebraMap K M (t i)))
    (hl : ∃ a : K, X l - algebraMap K M (t l) =
      algebraMap K M a * (X i - algebraMap K M (t i))) :
    Uniform ρ (X i - algebraMap K M (t i)) (adjoin K (Set.range X)) := by
  let R := Algebra.adjoin K (Set.range X)
  let Y (m : Label) : R := ⟨_,Algebra.subset_adjoin (Set.mem_range_self m)⟩
  let H (m : Label) := Y m - algebraMap K R (t m)
  have hz := (hx i).sub (hbase (t i))
  rw [sub_self] at hz
  have hr : ∀ x ∈ Set.range X, ∃ t, Reduces V x (ρ t) := by
    rintro _ ⟨m,rfl⟩
    exact ⟨_,hx m⟩
  apply finite_uniform (Set.finite_range X) hbase hr hn hz (H i).property
  intro e he D hd hD
  have ha : e ∘ Y = t := funext fun m => ρ.injective ((he (Y m)).unique (hx m))
  have hg : ∏ m, Y m = -1 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    rw [map_prod,map_neg,map_one]
    exact hp
  have hm (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) : ∑ m, Y m ^ n = 0 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum,map_pow,map_zero]
    exact hs n hn hn'
  have hu (m : Label) (hv : ∃ a : K, X m - algebraMap K M (t m) =
      algebraMap K M a * (X i - algebraMap K M (t i))) : D (Y m) = 0 := by
    obtain ⟨a,h⟩ := hv
    have hu : H m = algebraMap K R a * H i := Subtype.ext h
    have hh := congrArg D hu
    change D (Y m - algebraMap K R (t m)) = D (algebraMap K R a * H i) at hh
    have hz' : D (H i) = 0 := hD
    rwa [map_sub,hd.constant,sub_zero,hd,hd.constant,hz',mul_zero,mul_zero,add_zero] at hh
  have hc' : (univ.image (ρ ∘ (e ∘ Y))).card = 4 := by rw [ha];exact hc
  have hb' : BlockSums (ρ ∘ (e ∘ Y)) d := by rw [ha];exact hb
  have h₀ := input_chart hd hg hm hc' hb' hi hh (hu i ⟨1,by rw [map_one,one_mul]⟩)
    (hu j hj) (hu l hl)
  rintro x ⟨m,hm⟩
  rw [show x = Y m from Subtype.ext hm.symm,h₀]

end Septic.QuarticMotion
