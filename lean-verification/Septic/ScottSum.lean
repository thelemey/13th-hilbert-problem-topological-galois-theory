/-! Записка 31, §7. Два линейных отображения в доказательстве
неравенства Скотта. Порядок операторов тот же, что в тексте. -/
namespace Septic.ScottSum
open Lean.Grind
variable {V W : Type} [IntModule V] [IntModule W]
abbrev Op (V : Type) := V → V
def additive {U : Type} [IntModule U] (T : V → U) :=
  ∀ x y, T (x-y) = T x - T y

def action : List (Op V) → V → V
  | [], x => x
  | T::s, x => T (action s x)

def differences (s : List (Op V)) (x : V) := s.map fun T => T x - x

/-- На j-м месте префикс действует в порядке T₁⋯T_{j-1}. -/
def total : List (Op V) → List V → V
  | T::s, v::vs => v + T (total s vs)
  | _, _ => 0

theorem telescope (s : List (Op V)) (ha : ∀ T ∈ s, additive T) (x : V) :
    total s (differences s x) = action s x - x := by
  induction s with
  | nil =>
    change (0 : V) = x-x
    grind
  | cons T s ih =>
    have h := ha T (by simp)
    have k := ih (fun S hS => ha S (by simp [hS]))
    change T x - x + T (total s (differences s x)) = T (action s x) - x
    rw [k,h]
    grind

theorem into_kernel (s : List (Op V)) (ha : ∀ T ∈ s, additive T)
    (hp : ∀ x, action s x = x) (x : V) : total s (differences s x) = 0 := by
  rw [telescope s ha, hp]
  grind

theorem injective (s : List (Op V)) (ha : ∀ T ∈ s, additive T)
    (hf : ∀ x, (∀ T ∈ s, T x = x) → x = 0) {x y : V}
    (h : differences s x = differences s y) : x = y := by
  have hh : ∀ T ∈ s, T x - x = T y - y := by
    unfold differences at h
    exact List.map_inj_left.mp h
  have he : x - y = 0 := by
    apply hf
    intro T ht
    rw [ha T ht]
    have := hh T ht
    grind
  grind

/-- Зануление функционала на образе каждого отдельного слагаемого. -/
def annihilates : List (Op V) → (V → W) → Prop
  | [], _ => True
  | T::s, f => (∀ x, f (T x - x) = 0) ∧ annihilates s (f ∘ T)

def input : List (Op V) → List V → Prop
  | [], [] => True
  | T::s, v::vs => (∃ x, v = T x - x) ∧ input s vs
  | _, _ => False

theorem correct (s : List (Op V)) (x : V) : input s (differences s x) := by
  induction s with
  | nil => exact True.intro
  | cons T s ih => exact ⟨⟨x,rfl⟩,ih⟩

theorem zero {T : Op V} (ha : additive T) : T 0 = 0 := by
  have h := ha 0 0
  have e : (0 : V)-0 = 0 := by grind
  rw [e] at h
  grind

theorem origin (s : List (Op V)) (ha : ∀ T ∈ s, additive T) :
    total s (differences s 0) = 0 := by
  rw [telescope s ha]
  suffices action s 0 = 0 by rw [this]; grind
  induction s with
  | nil => rfl
  | cons T s ih =>
    rw [action, ih (fun S hs => ha S (by simp [hs]))]
    exact zero (ha T (by simp))

theorem dual (s : List (Op V)) (ha : ∀ T ∈ s, additive T) (f : V → W)
    (h : ∀ v, input s v → f (total s v) = 0) : annihilates s f := by
  induction s generalizing f with
  | nil => exact True.intro
  | cons T s ih =>
    have hT := zero (ha T (by simp))
    have ht : ∀ S ∈ s, additive S := fun S hs => ha S (by simp [hs])
    constructor
    · intro x
      have hh := h ((T x-x) :: differences s 0) ⟨⟨x,rfl⟩,correct s 0⟩
      rw [total, origin s ht, hT, AddCommMonoid.add_zero] at hh
      exact hh
    · apply ih ht (f ∘ T)
      intro v hv
      have hh := h ((T 0-0) :: v) ⟨⟨0,rfl⟩,hv⟩
      have he : T 0-0 = 0 := by grind
      rw [total,he,AddCommMonoid.zero_add] at hh
      exact hh

theorem invariant (s : List (Op V)) (f : V → W) (hf : additive f)
    (h : annihilates s f) : ∀ T ∈ s, f ∘ T = f := by
  induction s with
  | nil => simp
  | cons T s ih =>
    rw [annihilates] at h
    have e : f ∘ T = f := by
      funext x
      have ht := h.1 x
      rw [hf] at ht
      change f (T x) = f x
      grind
    have k := h.2
    rw [e] at k
    intro S hS
    rcases List.mem_cons.mp hS with rfl | hs
    · exact e
    · exact ih k S hs

theorem scott (u r k : Nat) (rank_nullity : r = u + k) (hin : u ≤ k) :
    2*u ≤ r := by omega

theorem tower (b q : Nat → Nat) (h0 : b 0 = 0)
    (step : ∀ i, 2*b (i+1) ≤ 2*b i + q i) (n : Nat) :
    2*b n ≤ ((List.range n).map q).sum := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append_nat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have := step n
    omega

end Septic.ScottSum
