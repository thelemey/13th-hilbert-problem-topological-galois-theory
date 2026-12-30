import Septic.MixedPencil

/-! Записка 03, теорема 4. Координаты в базисе v₁,v₂,v₃
первых множителей. Для второй координаты нет ограничения на размерность. -/
namespace Septic.TraceCopies
open Lean.Grind MixedPencil

variable {K I H : Type} [Field K]

theorem isolate (u : Fin 3 → I → K) (hn : ∀ i, ∃ t, u i t ≠ 0)
    (hd : ¬ ∀ i j, same (u i) (u j)) :
    ∃ i, ∀ j, same (u i) (u j) → j = i := by
  by_cases h : same (u 0) (u 1)
  · have h' : ¬ same (u 0) (u 2) := by
      intro h'
      have all (i : Fin 3) : same (u 0) (u i) := by
        match i with
        | 0 => intro a b; grind
        | 1 => exact h
        | 2 => exact h'
      exact hd (fun i j => chain (hn 0) (flip (all i)) (all j))
    refine ⟨2,fun j => ?_⟩
    match j with
    | 0 => exact fun e => False.elim (h' (flip e))
    | 1 => exact fun e => False.elim (h' (chain (hn 1) h (flip e)))
    | 2 => exact fun _ => rfl
  by_cases h' : same (u 0) (u 2)
  · refine ⟨1,fun j => ?_⟩
    match j with
    | 0 => exact fun e => False.elim (h (flip e))
    | 1 => exact fun _ => rfl
    | 2 => exact fun e => False.elim (h (chain (hn 2) h' (flip e)))
  refine ⟨0,fun j => ?_⟩
  match j with
  | 0 => exact fun _ => rfl
  | 1 => exact fun e => False.elim (h e)
  | 2 => exact fun e => False.elim (h' e)

theorem direction {x y : I → K} {a b : K} (ha : a ≠ 0)
    (h : ∀ t, a*x t = b*y t) : same x y := by
  intro i j
  have hi := h i
  have hj := h j
  have he : a*(x i*y j-x j*y i) = 0 := by grind
  exact (Field.of_mul_eq_zero he).resolve_left ha

/-- Транзитивность полулинейного действия используется только для
переноса совпадения направлений второго множителя и различия первых. -/
def Transport (v : H → Fin 3 → K) (η : H → I → K) :=
  ∀ x y z, same (η x) (η y) → ¬ same (v x) (v y) →
    ∃ t, same (η z) (η t) ∧ ¬ same (v z) (v t)

theorem three (v : H → Fin 3 → K) (η : H → I → K) (p : Fin 3 → H)
    (hv : ∀ j, ∃ i, v j i ≠ 0) (hn : ∀ j, ∃ t, η j t ≠ 0)
    (hd : ¬ ∀ i j, same (η i) (η j))
    (span : ∀ j, ∃ c : Fin 3 → K, ∀ i t, v j i * η j t = c i * η (p i) t)
    (tr : Transport v η) :
    ∀ j, ∃ i, same (v j) (v (p i)) := by
  have support (j : H) (i : Fin 3) (h : v j i ≠ 0) : same (η j) (η (p i)) := by
    obtain ⟨c,hc⟩ := span j
    exact direction h (hc i)
  have covers (j : H) : ∃ i, same (η j) (η (p i)) := by
    obtain ⟨i,hi⟩ := hv j
    exact ⟨i,support j i hi⟩
  have diff : ¬ ∀ i j, same (η (p i)) (η (p j)) := by
    intro he
    apply hd
    intro x y
    obtain ⟨i,hi⟩ := covers x
    obtain ⟨j,hj⟩ := covers y
    exact chain (hn (p j)) (chain (hn (p i)) hi (he i j)) (flip hj)
  obtain ⟨i,hi⟩ := isolate (fun a => η (p a)) (fun a => hn (p a)) diff
  have single (x : H) (h : same (η (p i)) (η x)) (a : Fin 3) (ha : a ≠ i) : v x a = 0 :=
    Classical.byContradiction fun he => ha (hi a (chain (hn x) h (support x a he)))
  have refl : same (η (p i)) (η (p i)) := by intro a b; grind
  intro j
  obtain ⟨a,ha⟩ := covers j
  refine ⟨a,Classical.byContradiction fun e => ?_⟩
  obtain ⟨t,ht,ht'⟩ := tr j (p a) (p i) ha e
  apply ht'
  intro b c
  by_cases hb : b = i
  · by_cases hc : c = i
    · rw [hb,hc]; grind
    · rw [single t ht c hc,single (p i) refl c hc]; grind
  · rw [single (p i) refl b hb,single t ht b hb]; grind

end Septic.TraceCopies
