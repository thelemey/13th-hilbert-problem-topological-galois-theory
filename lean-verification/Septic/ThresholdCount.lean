import Septic.ThresholdMarks

/-! Записка 53. Две суммы по ветвлению с шестью возможными ненулевыми вкладами. Сложение по слоям. -/
namespace Septic.Threshold
open Finset
open scoped Classical

def Counts (r b : ℤ) : Prop :=
  ∃ a c d e f g : ℕ,
    r = 1260*a + 1680*c + 1890*d + 2016*e + 2100*f + 2160*g ∧
    196560*a + 94080*c + 157500*d + 201600*e ≤ b

theorem Counts.zero {b : ℤ} (hb : 0 ≤ b) : Counts 0 b :=
  ⟨0,0,0,0,0,0,by norm_num,by simpa using hb⟩

theorem Counts.add {r b s t : ℤ} (hr : Counts r b) (hs : Counts s t) :
    Counts (r+s) (b+t) := by
  obtain ⟨a,c,d,e,f,g,h₁,h₂⟩ := hr
  obtain ⟨i,j,k,l,m,n,h₃,h₄⟩ := hs
  refine ⟨a+i,c+j,d+k,e+l,f+m,g+n,?_,?_⟩ <;> simp only [Nat.cast_add] <;> omega

theorem Counts.sum {X : Type} (S : Finset X) (r b : X → ℤ)
    (h : ∀ i ∈ S, Counts (r i) (b i)) : Counts (∑ i ∈ S, r i) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Counts.zero le_rfl
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Counts.pos {r b : ℤ} (hr : Counts r b) (h : 0 < r) : 1260 ≤ r := by
  obtain ⟨a,c,d,e,f,g,h₁,_⟩ := hr
  by_cases hn : a+c+d+e+f+g = 0 <;> omega

theorem Counts.nonneg {r b : ℤ} (hr : Counts r b) : 0 ≤ r := by
  obtain ⟨a,c,d,e,f,g,h₁,_⟩ := hr
  omega

end Septic.Threshold
