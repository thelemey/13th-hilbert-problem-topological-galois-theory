/-! Записка 23, §6. Старший коэффициент многочлена, имеющего
больше различных нулей, чем его степень. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {F I : Type} [Field F]

def Leading (a : F) : Nat → (F → F) → Prop
  | 0, f => ∀ t, f t = a
  | n+1, f => ∃ b g, (∀ t, f t = b+t*g t) ∧ Leading a n g

theorem divided {n : Nat} {a : F} {f : F → F} (h : Leading a (n+1) f) (r : F) :
    ∃ g, Leading a n g ∧ ∀ t, f t-f r = (t-r)*g t := by
  induction n generalizing f with
  | zero =>
    obtain ⟨b,g,he,hg⟩ := h
    change ∀ t, g t = a at hg
    refine ⟨fun _ => a,fun _ => rfl,?_⟩
    intro t
    rw [he t,he r,hg t,hg r]
    grind
  | succ n ih =>
    obtain ⟨b,g,he,hg⟩ := h
    obtain ⟨p,hp,hd⟩ := ih hg
    refine ⟨fun t => g r+t*p t,⟨g r,p,fun _ => rfl,hp⟩,?_⟩
    intro t
    rw [he t,he r]
    have := hd t
    grind

theorem lead_zero {n : Nat} {a : F} {f : F → F} (x : I → F)
    (hi : ∀ i j, x i = x j → i = j)
    (s : List I) (hs : s.Nodup) (hn : s.length = n+1)
    (h : Leading a n f) (hz : ∀ i ∈ s, f (x i) = 0) : a = 0 := by
  induction n generalizing f s with
  | zero =>
    cases s with
    | nil => simp at hn
    | cons i s =>
      change ∀ t, f t = a at h
      exact (h (x i)).symm.trans (hz i (by simp))
  | succ n ih =>
    cases s with
    | nil => simp at hn
    | cons i s =>
      obtain ⟨g,hg,he⟩ := divided h (x i)
      obtain ⟨hm,hs⟩ := List.nodup_cons.mp hs
      apply ih s hs (by simpa using hn) hg
      intro j hj
      have hh := he (x j)
      rw [hz i (by simp),hz j (by simp [hj])] at hh
      have hne : x j-x i ≠ 0 := by
        intro hji
        have h' := hi j i (by grind)
        exact hm (h' ▸ hj)
      exact (Field.of_mul_eq_zero (show (x j-x i)*g (x j) = 0 by rw [← hh]; grind)).resolve_left hne

theorem degree_five {a b c d e f : F} (x : Fin 7 → F)
    (hi : ∀ i j, x i = x j → i = j)
    (hz : ∀ i, a*(x i)^5+b*(x i)^4+c*(x i)^3+d*(x i)^2+e*x i+f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  let p₀ := fun _ : F => a
  let p₁ := fun t => b+t*p₀ t
  let p₂ := fun t => c+t*p₁ t
  let p₃ := fun t => d+t*p₂ t
  let p₄ := fun t => e+t*p₃ t
  let p₅ := fun t => f+t*p₄ t
  have ha : Leading a 5 p₅ :=
    ⟨f,p₄,fun _ => rfl,e,p₃,fun _ => rfl,d,p₂,fun _ => rfl,
      c,p₁,fun _ => rfl,b,p₀,fun _ => rfl,fun _ => rfl⟩
  have he (i) : p₅ (x i) = 0 := by
    have hh := hz i
    unfold p₅ p₄ p₃ p₂ p₁ p₀
    grind
  have h₀ := lead_zero x hi [0,1,2,3,4,5] (by decide) rfl ha (fun i _ => he i)
  have h₁ : b = 0 := by
    apply lead_zero (n := 4) (f := p₅) x hi [0,1,2,3,4] (by decide) rfl
    · exact ⟨f,p₄,fun _ => rfl,e,p₃,fun _ => rfl,d,p₂,fun _ => rfl,
        c,p₁,fun _ => rfl,fun t => by unfold p₁ p₀; rw [h₀]; grind⟩
    exact fun i _ => he i
  have h₂ : c = 0 := by
    apply lead_zero (n := 3) (f := p₅) x hi [0,1,2,3] (by decide) rfl
    · exact ⟨f,p₄,fun _ => rfl,e,p₃,fun _ => rfl,d,p₂,fun _ => rfl,
        fun t => by unfold p₂ p₁ p₀; rw [h₀,h₁]; grind⟩
    exact fun i _ => he i
  have h₃ : d = 0 := by
    apply lead_zero (n := 2) (f := p₅) x hi [0,1,2] (by decide) rfl
    · exact ⟨f,p₄,fun _ => rfl,e,p₃,fun _ => rfl,
        fun t => by unfold p₃ p₂ p₁ p₀; rw [h₀,h₁,h₂]; grind⟩
    exact fun i _ => he i
  have h₄ : e = 0 := by
    apply lead_zero (n := 1) (f := p₅) x hi [0,1] (by decide) rfl
    · exact ⟨f,p₄,fun _ => rfl,
        fun t => by unfold p₄ p₃ p₂ p₁ p₀; rw [h₀,h₁,h₂,h₃]; grind⟩
    exact fun i _ => he i
  have hf := hz 0
  rw [h₀,h₁,h₂,h₃,h₄] at hf
  exact ⟨h₀,h₁,h₂,h₃,h₄,by grind⟩

end Septic.SurfaceRoots
