import Septic.NinetyMinimal

/-! Записка 52. В минимальной системе нельзя понизить одно скручивание заменой столбца. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}

omit [DecidableEq ι] in
theorem rational_combination {c : ι → M} (h : ∀ i, A.col i ∈ V)
    (hc : ∀ i, c i ∈ k⟮s⟯) : A *ᵥ c ∈ V := by
  let f (i : ι) := (⟨c i,hc i⟩ : k⟮s⟯) • A.col i
  have he : A *ᵥ c = ∑ i, f i := by
    funext j
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    change A j i * c i = (⟨c i,hc i⟩ : k⟮s⟯) • A j i
    rw [Algebra.smul_def,mul_comm]
    rfl
  rw [he]
  exact V.sum_mem fun i _ => V.smul_mem _ (h i)

theorem det_replace (A : Matrix ι ι M) (j : ι) (c : ι → M) :
    (A.updateCol j (A *ᵥ c)).det = c j * A.det := by
  have he : A *ᵥ c = fun k => ∑ i, c i • A k i := by
    funext a
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he,det_updateCol_sum,smul_eq_mul]

theorem Minimal.no_replace (F : Minimal B V d A) {c : ι → M}
    (hc : ∀ i, c i ∈ k⟮s⟯) (hj : c j ≠ 0) (ht : Twist B (d j-1) (A *ᵥ c)) : False := by
  let E := A.updateCol j (A *ᵥ c)
  let t (i : ι) := d i - if i = j then 1 else 0
  have he : E.col j = A *ᵥ c := by ext; simp [E]
  have hu (i : ι) (hi : i ≠ j) : E.col i = A.col i := by ext; simp [E,hi]
  have h : Frame B V t E := by
    constructor
    · rw [show E.det = _ from det_replace A j c]
      exact mul_ne_zero hj F.1.independent
    · intro i
      by_cases hi : i = j
      · rw [hi,he]
        exact rational_combination F.1.member hc
      rw [hu i hi]
      exact F.1.member _
    · intro i
      by_cases hi : i = j
      · rw [hi,he]
        simpa [t] using ht
      rw [hu i hi,show t i = d i by simp [t,hi]]
      exact F.1.bounds _
  have hh := F.2 t E h
  simp [t,sum_sub_distrib] at hh

omit [DecidableEq ι] in
theorem highest {c : ι → k} (hn : c ≠ 0) (d : ι → ℤ) :
    ∃ j, c j ≠ 0 ∧ ∀ i, c i ≠ 0 → d i ≤ d j := by
  let T := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj,h⟩ := exists_max_image T d ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨j,(mem_filter.mp hj).2,fun r hr => h r (mem_filter.mpr ⟨mem_univ _,hr⟩)⟩

end Septic.Ninety
