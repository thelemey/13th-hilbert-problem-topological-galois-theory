import Septic.CrossRatio

/-! Записка 41, лемма 4. В точке с меткой 2 используется
однородная пара (1,0). Значение деления на нуль в поле не
подменяет бесконечность проективной прямой. -/
namespace Septic
open IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

def normalized (y : Label → M) (i : Label) := cross y i 0 1 2
def pointP (y : Label → M) (i : Label) := if i = 2 then 1 else normalized y i
def pointQ (M : Type) [Field M] (i : Label) : M := if i = 2 then 0 else 1

def weight (y : Label → M) (i : Label) :=
  if i = 2 then (y 2-y 0)*(y 1-y 2) else (y i-y 2)*(y 1-y 0)

noncomputable abbrev crossField (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  adjoin k (Set.range (normalized y))

theorem weight_ne (hi : Function.Injective y) (i : Label) : weight y i ≠ 0 := by
  unfold weight
  split_ifs with h
  · exact mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide))) (sub_ne_zero.mpr (hi.ne (by decide)))
  · exact mul_ne_zero (sub_ne_zero.mpr (hi.ne h)) (sub_ne_zero.mpr (hi.ne (by decide)))

theorem weight_p (hi : Function.Injective y) (i : Label) :
    weight y i * pointP y i = (y i-y 0)*(y 1-y 2) := by
  by_cases h : i = 2
  · simp [h,weight,pointP]
  have hw := weight_ne hi i
  simp only [pointP,weight,if_neg h,normalized,cross] at hw ⊢
  exact mul_div_cancel₀ _ hw

theorem weight_q (y : Label → M) (i : Label) :
    weight y i * pointQ M i = (y i-y 2)*(y 1-y 0) := by
  by_cases h : i = 2 <;> simp [h,weight,pointQ]

theorem normalized_bracket (hi : Function.Injective y) (i j : Label) :
    weight y i * weight y j * bracket (pointP y) (pointQ M) i j =
      (y 1-y 2)*(y 1-y 0)*(y 0-y 2) * (y i-y j) := by
  rw [bracket,mul_sub,mul_mul_mul_comm (weight y i) (weight y j),mul_mul_mul_comm (weight y i) (weight y j),
    weight_p hi,weight_q,weight_q,weight_p hi]
  ring

theorem normalized_cross (hi : Function.Injective y) (i a b c : Label) :
    crossHom (pointP y) (pointQ M) i a b c = cross y i a b c :=
  cross_of_bracket (weight_ne hi)
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide)))
      (sub_ne_zero.mpr (hi.ne (by decide)))) (sub_ne_zero.mpr (hi.ne (by decide))))
    (normalized_bracket hi) i a b c

theorem cross_mem (k : Type) [Field k] [Algebra k M] (hi : Function.Injective y)
    (i a b c : Label) : cross y i a b c ∈ crossField k y := by
  let D := crossField k y
  have hp (j : Label) : pointP y j ∈ D := by
    unfold pointP
    split_ifs
    · exact D.one_mem
    · exact subset_adjoin k _ (Set.mem_range_self _)
  have hq (j : Label) : pointQ M j ∈ D := by
    unfold pointQ
    split_ifs
    · exact D.zero_mem
    · exact D.one_mem
  have hb (j l : Label) : bracket (pointP y) (pointQ M) j l ∈ D :=
    D.sub_mem (D.mul_mem (hp j) (hq l)) (D.mul_mem (hq j) (hp l))
  rw [← normalized_cross hi]
  exact D.div_mem (D.mul_mem (hb i a) (hb b c)) (D.mul_mem (hb i c) (hb b a))

theorem normalized_ne (hi : Function.Injective y) {i j : Label} (hi' : i ≠ 2)
    (hj' : j ≠ 2) (hij : i ≠ j) : normalized y i ≠ normalized y j := by
  intro he
  have hn := normalized_bracket hi i j
  simp only [bracket,pointP,pointQ,if_neg hi',if_neg hj',he,mul_one,one_mul,sub_self,mul_zero] at hn
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide)))
    (sub_ne_zero.mpr (hi.ne (by decide)))) (sub_ne_zero.mpr (hi.ne (by decide))))
    (sub_ne_zero.mpr (hi.ne hij)) hn.symm

end Septic
