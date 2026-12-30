import Septic.PriceJMSeeds

/-! Записка 58. §8. Проверка допустимости переходов между весами. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}
variable {z : ℕ → ℤ}
variable {p : List ℤ} {L : List (List ℤ)}

def Occurs (s : ℕ → Module.End k V) (n : ℕ) (p : List ℤ) : Prop :=
  p.length = n ∧ IntWeight s n (atZ p)

theorem IntWeight.occurs (hw : IntWeight s n z) : Occurs s n (word n z) := by
  obtain ⟨v,hv,he⟩ := hw
  refine ⟨word_length,v,hv,fun i hi => ?_⟩
  change X s i v = (atZ (word n z) i : k) • v
  rw [at_word hi];exact he i hi

def move (p : List ℤ) (i : ℕ) : List ℤ :=
  if i+1 < p.length ∧ atZ p (i+1) ≠ atZ p i + 1 ∧ atZ p (i+1) ≠ atZ p i - 1
  then word p.length (exchange (atZ p) i)
  else p

theorem Occurs.move [CharZero k] (hp : Occurs s n p) (h : Chain s n) (i : ℕ) :
    Occurs s n (JM.move p i) := by
  rw [JM.move,hp.1]
  split
  · rename_i he
    exact (hp.2.permute h he.1 he.2.1 he.2.2).occurs
  exact hp

def paths (p : List ℤ) (L : List (List ℤ)) : List (ℕ × ℕ) → List (List ℤ)
  | [] => L
  | (r,i)::t => paths p (move (L[r]?.getD p) i :: L) t

theorem Occurs.paths [CharZero k] (hp : Occurs s n p) (h : Chain s n)
    (t : List (ℕ × ℕ)) (hL : ∀ q ∈ L, Occurs s n q) :
    ∀ q ∈ JM.paths p L t, Occurs s n q := by
  induction t generalizing L with
  | nil => exact hL
  | cons a t ih =>
    obtain ⟨r,i⟩ := a
    rw [JM.paths]
    apply ih
    rw [List.forall_mem_cons]
    refine ⟨Occurs.move ?_ h i,hL⟩
    by_cases hr : r < L.length
    · rw [List.getElem?_eq_getElem hr]
      exact hL _ (List.getElem_mem hr)
    rw [List.getElem?_eq_none (by omega)]
    exact hp

theorem Occurs.no_repeat [CharZero k] (hp : Occurs s n p) (h : Chain s n) (hr : Realized s)
    (hi : i+2 < n) : atZ p i ≠ atZ p (i+2) := by
  have hw := hp.2
  unfold IntWeight at hw
  exact fun he => hw.triple h hr hi (congrArg (Int.cast (R:=k)) he)

end JM

end Septic.Price
