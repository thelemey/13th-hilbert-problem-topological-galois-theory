import Mathlib.Data.List.Dedup
import Septic.PriceJMDescent

/-! Записка 58. §8. Полный список исходных весов для последующего перебора. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}
variable {z : ℕ → ℤ}

def word (n : ℕ) (z : ℕ → ℤ) := (List.range n).map z
def atZ (w : List ℤ) (i : ℕ) : ℤ := w[i]?.getD 0

@[simp] theorem word_length : (word n z).length = n := by simp [word]

theorem at_word (hi : i < n) : atZ (word n z) i = z i := by
  rw [atZ,List.getElem?_eq_getElem (by simpa using hi)]
  simp [word]

def candidates (w : List ℤ) : List ℤ :=
  if w = [] then [0] else (w.flatMap (fun x => [x+1,x-1])).reverse.dedup.reverse

def allowed (i : ℕ) (w : List ℤ) (a : ℤ) : Bool :=
  decide ((0 < i → a ≠ atZ w (i-1) ∧ a ≤ atZ w (i-1) + 1) ∧
    (1 < i → a ≠ atZ w (i-2)))

def seeds : ℕ → List (List ℤ)
  | 0 => [[]]
  | i+1 => (seeds i).flatMap fun w =>
    ((candidates w).filter (allowed i w)).map (fun a => w ++ [a])

theorem IntWeight.next_value [CharZero k] (hw : IntWeight s n z) (h : Chain s n)
    (hr : Realized s) (hi : i < n) : z i ∈ candidates (word i z) := by
  cases i with
  | zero =>
    have := hw.bound h hr hi
    simp [word,candidates,show z 0 = 0 by omega]
  | succ i =>
    have hn : word (i+1) z ≠ [] := by
      intro he
      have hh := word_length (n:=i+1) (z:=z)
      rw [he,List.length_nil] at hh
      omega
    unfold IntWeight at hw
    obtain ⟨j,hj,hc⟩ := hw.anchor h hr hi
    rw [candidates,if_neg hn,List.mem_reverse,List.mem_dedup,List.mem_reverse]
    refine List.mem_flatMap.mpr ⟨z j,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases hc with ha | ha
    · exact Or.inl (Int.cast_injective (α:=k) (by rw [Int.cast_add,Int.cast_one];exact ha))
    exact Or.inr (Int.cast_injective (α:=k) (by rw [Int.cast_sub,Int.cast_one];exact ha))

theorem IntWeight.seed [CharZero k] (hw : IntWeight s n z) (h : Chain s n)
    (hr : Realized s) (hd : ∀ i, i+1 < n → z (i+1) ≤ z i + 1)
    (hi : i ≤ n) : word i z ∈ seeds i := by
  induction i with
  | zero => simp [word,seeds]
  | succ i ih =>
    rw [seeds]
    refine List.mem_flatMap.mpr ⟨word i z,ih (by omega),
      List.mem_map.mpr ⟨z i,List.mem_filter.mpr ⟨hw.next_value h hr hi,?_⟩,?_⟩⟩
    · unfold IntWeight at hw
      rw [allowed,decide_eq_true_eq]
      constructor
      · intro hp
        rw [at_word (by omega)]
        have hn := hw.neighbours h hr (show i-1+1 < n by omega)
        have hh := hd (i-1) (by omega)
        rw [Nat.sub_add_cancel hp] at hn hh
        exact ⟨fun he => hn (congrArg (Int.cast (R:=k)) he.symm),hh⟩
      intro hp
      rw [at_word (by omega)]
      have hn := hw.triple h hr (show i-2+2 < n by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at hn
      exact fun he => hn (congrArg (Int.cast (R:=k)) he.symm)
    simp [word,List.range_succ]

set_option maxHeartbeats 1000000 in
theorem seed_count : (seeds 7).length = 54 := by decide +kernel

end JM

end Septic.Price
