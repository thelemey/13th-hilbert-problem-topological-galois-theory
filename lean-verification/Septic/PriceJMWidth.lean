import Septic.PriceJMPaths

/-! Записка 58. §8. Различные списки весов дают независимые векторы. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}
variable {z : ℕ → ℤ}
variable {p : List ℤ} {L : List (List ℤ)}

theorem eq_atZ {q : List ℤ} (hp : p.length = n) (hq : q.length = n)
    (he : ∀ i < n, atZ p i = atZ q i) : p = q := by
  apply List.ext_getElem (hp.trans hq.symm)
  intro i hi hj
  have hh := he i (by omega)
  rw [atZ,atZ,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at hh
  exact hh

theorem width [CharZero k] [FiniteDimensional k V]
    (hl : ∀ p ∈ L, Occurs s n p) (hu : L.Nodup) : L.length ≤ finrank k V := by
  let I := L.toFinset
  have hp (p : I) := hl p.val (List.mem_toFinset.mp p.property)
  have he (p : I) : ∃ v, v ≠ 0 ∧ Joint s n (fun i => (atZ p.val i : k)) v := (hp p).2
  choose v hn hv using he
  have hi : LinearIndependent k v := by
    apply separate_vectors hn
    intro p q hh
    by_contra! h
    apply hh
    apply Subtype.ext
    apply eq_atZ (hp p).1 (hp q).1
    intro i hi
    apply Int.cast_injective (α:=k)
    exact h (X s i) (fun r => (atZ r.val i : k)) (fun r => hv r i hi)
  have hcard := hi.fintype_card_le_finrank
  simp only [I,Fintype.card_coe,List.toFinset_card_of_nodup hu] at hcard
  exact hcard

def Reflects (s : ℕ → Module.End k V) (n : ℕ) : Prop :=
  ∀ p, Occurs s n p → Occurs s n (p.map Neg.neg)

theorem reflects_of_odd (J : Module.End k V) (hj : Function.Injective J)
    (hs : ∀ i, i+1 < n → ∀ v, s i (J v) = - J (s i v)) : Reflects s n := by
  have hx (i : ℕ) (hi : i < n) (v : V) : X s i (J v) = -J (X s i v) := by
    induction i generalizing v with
    | zero => simp [X]
    | succ i ih =>
      rw [X,LinearMap.add_apply,LinearMap.add_apply,Module.End.mul_apply,
        Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply,
        hs i hi,map_neg,ih (by omega),neg_neg,hs i hi,map_add,neg_add]
  rintro p ⟨hl,v,hv,he⟩
  refine ⟨by rw [List.length_map,hl],J v,fun h => hv (hj (h.trans (map_zero J).symm)),?_⟩
  intro i hi
  have hp : atZ (p.map Neg.neg) i = -atZ p i := by
    rw [atZ,atZ,List.getElem?_eq_getElem (by simp [hl,hi]),List.getElem?_eq_getElem
      (show i < p.length by omega)]
    simp
  rw [hx i hi,he i hi,map_smul]
  simp only [hp,Int.cast_neg,neg_smul]

end JM

end Septic.Price
