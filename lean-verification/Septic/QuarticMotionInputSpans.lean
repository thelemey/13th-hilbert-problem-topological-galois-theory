import Septic.QuarticMotionAllPieces
import Septic.QuarticMotionInputResidues

/-! Записка 62. §8. Три независимые координаты порождают кокасательное пространство входа. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}
variable {l : Label} [Algebra k (Resid V)]
variable {f : Algebra.adjoin k (Set.range X) →ₐ[k] k}

noncomputable def affineLabel (k : Type) [Field k] [Algebra k M] (X : Label → M) (i : Label) :
    Algebra.adjoin k (Set.range X) := ⟨_,Algebra.subset_adjoin (Set.mem_range_self i)⟩

variable [CharZero k] [CharZero M] [CharZero (Resid V)]

set_option maxHeartbeats 800000 in
theorem input_spans (hx : RootLabels A B Z' X)
    (ht : f ∘ affineLabel k X = t)
    (hc : (univ.image (algebraMap k (Resid V) ∘ t)).card = 4)
    (hb : BlockSums (algebraMap k (Resid V) ∘ t) d)
    (hi : d i ≠ 0) (hh : AlgebraicIndependent k (twoRatios d i j l))
    (hn : increment X t i ≠ 0) :
    ChartSpans f (chartField X t i j l) (increment X t i) := by
  let R := Algebra.adjoin k (Set.range X)
  let Y := affineLabel k X
  let T := chartField X t i j l
  let h := increment X t i
  have hp : ∏ m, Y m = -1 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    rw [map_prod,map_neg,map_one]
    exact input_product hx
  have hs (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) : ∑ m, Y m ^ n = 0 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum,map_pow,map_zero]
    exact hamilton_powers (septic_hamilton hx) n hn hn'
  intro D hd hz
  have hu (m : Label) (hm : increment X t m / h ∈ T) : D (Y m) = 0 := by
    have hg : f (Y m) = t m := congrFun ht m
    have hv := hz (Y m - algebraMap k R (f (Y m))) (center_in_kernel _ _)
      ⟨⟨_,hm⟩,0,zero_mem _,by
        rw [hg,pow_one]
        change increment X t m = h * (increment X t m / h) + 0
        rw [mul_div_cancel₀ _ hn,add_zero]⟩
    rwa [map_sub,hd.constant,sub_zero] at hv
  have hc' : (univ.image (algebraMap k (Resid V) ∘ (f ∘ Y))).card = 4 := by rw [ht];exact hc
  have hb' : BlockSums (algebraMap k (Resid V) ∘ (f ∘ Y)) d := by rw [ht];exact hb
  have hm (n : Fin 2) : twoRatios (increment X t) i j l n ∈ T :=
    subset_adjoin k _ (Set.mem_range_self n)
  have he := input_chart hd hp hs hc' hb' hi hh (hu i (by
    change increment X t i / increment X t i ∈ T
    rw [div_self hn];exact one_mem _)) (hu j (hm 0)) (hu l (hm 1))
  apply point_vanish hd
  rintro x ⟨m,hm'⟩
  rw [show x = Y m from Subtype.ext hm'.symm,he]

end Septic.QuarticMotion
