import Septic.PriceJMAnchor

/-! Записка 58. §8. Целые веса и выбор последовательности с ограничением на рост. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}
variable {z : ℕ → ℤ}

def IntWeight (s : ℕ → Module.End k V) (n : ℕ) (z : ℕ → ℤ) : Prop :=
  Weight s n (fun i => (z i : k))

theorem Weight.to_int [CharZero k] (hw : Weight s n c) (h : Chain s n) (hr : Realized s) :
    ∃ z, IntWeight s n z := by
  have he (i : ℕ) : ∃ t : ℤ, i < n → c i = t := by
    by_cases hi : i < n
    · obtain ⟨t,_,_,ht⟩ := hw.integral h hr hi
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h' => (hi h').elim⟩
  choose z hz using he
  obtain ⟨v,hn,hv⟩ := hw
  exact ⟨z,v,hn,fun i hi => by rw [hv i hi,hz i hi]⟩

theorem IntWeight.bound [CharZero k] (hw : IntWeight s n z) (h : Chain s n) (hr : Realized s)
    (hi : i < n) : -(i:ℤ) ≤ z i ∧ z i ≤ i := by
  unfold IntWeight at hw
  obtain ⟨t,h₁,h₂,he⟩ := hw.integral h hr hi
  have ht : z i = t := Int.cast_injective (α:=k) he
  exact ht.symm ▸ And.intro h₁ h₂

theorem IntWeight.permute [CharZero k] (hw : IntWeight s n z) (h : Chain s n)
    (hi : i+1 < n) (h₁ : z (i+1) ≠ z i + 1) (h₂ : z (i+1) ≠ z i - 1) :
    IntWeight s n (exchange z i) := by
  unfold IntWeight at hw ⊢
  have he : (fun j => ((exchange z i j : ℤ) : k)) = exchange (fun j => (z j : k)) i := by
    funext j
    unfold exchange
    split_ifs <;> rfl
  rw [he]
  by_contra ht
  rcases hw.step h hi ht with hu|hu
  · apply h₁
    exact Int.cast_injective (α:=k) (by rw [Int.cast_add,Int.cast_one];exact hu)
  apply h₂
  exact Int.cast_injective (α:=k) (by rw [Int.cast_sub,Int.cast_one];exact hu)

def potential (b n : ℕ) (z : ℕ → ℤ) :=
  ∑ j ∈ range n, j * (z j + (b:ℤ)).toNat

theorem potential_lt (b : ℕ) (hi : i+1 < n) (hl : -(b:ℤ) ≤ z i)
    (hu : z i < z (i+1)) : potential b n (exchange z i) < potential b n z := by
  unfold potential
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    by_cases he : n = i+1
    · subst n
      rw [sum_range_succ,sum_range_succ]
      have ht : (∑ j ∈ range i, j * (exchange z i j + (b:ℤ)).toNat) =
          ∑ j ∈ range i, j * (z j + (b:ℤ)).toNat := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [exchange,if_neg (by omega),if_neg (by omega)]
      rw [ht,exchange,if_pos rfl,exchange,if_neg (by omega),if_pos rfl,
        Nat.succ_mul,Nat.succ_mul]
      omega
    rw [show exchange z i n = z n by rw [exchange,if_neg (by omega),if_neg he]]
    exact Nat.add_lt_add_right (ih (by omega)) _

theorem Chain.descending [CharZero k] [FiniteDimensional k V] [IsAlgClosed k] [Nontrivial V]
    (h : Chain s n) (hr : Realized s) :
    ∃ z, IntWeight s n z ∧ ∀ i, i+1 < n → z (i+1) ≤ z i + 1 := by
  obtain ⟨c,hc⟩ := h.exists_weight
  obtain ⟨w,hw⟩ := hc.to_int h hr
  have he : ∃ p, ∃ z, IntWeight s n z ∧ potential n n z = p := ⟨_,w,hw,rfl⟩
  obtain ⟨z,hz,hp⟩ := Nat.find_spec he
  refine ⟨z,hz,fun i hi => ?_⟩
  by_contra! hu
  have hh := hz.permute h hi (by omega) (by omega)
  have hl := (hz.bound h hr (show i < n by omega)).1
  have ht := Nat.find_min' he ⟨_,hh,rfl⟩
  rw [← hp] at ht
  exact (potential_lt n hi (z:=z) (by omega) (by omega)).not_ge ht

end JM

end Septic.Price
