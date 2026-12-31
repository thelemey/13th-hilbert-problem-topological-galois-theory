import Septic.SurfaceTrace

/-! Записка 23, §6. Всякий вектор значений на семи различных
корнях представим многочленом степени не выше шести. -/
namespace Septic.SurfaceRoots
open Lean.Grind
variable {F I : Type} [Field F]

def Horner : Nat → (F → F) → Prop
  | 0, f => ∀ t, f t = 0
  | n+1, f => ∃ a g, (∀ t, f t = a+t*g t) ∧ Horner n g

theorem prepend {f : F → F} {n : Nat} (h : Horner n f) (b r : F) :
    Horner (n+1) (fun t => b+(t-r)*f t) := by
  induction n generalizing f b with
  | zero =>
    change ∀ t, f t = 0 at h
    exact ⟨b,fun _ => 0,fun t => by simp only [h]; grind,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,g,he,hg⟩ := h
    refine ⟨b-r*a,fun t => a+(t-r)*g t,?_,ih hg a⟩
    intro t
    simp only [he]
    grind

theorem interpolate (x : I → F) (hx : ∀ i j, x i = x j → i = j)
    (s : List I) (hn : s.Nodup) (y : I → F) :
    ∃ f : F → F, Horner s.length f ∧ ∀ i ∈ s, f (x i) = y i := by
  induction s generalizing y with
  | nil => exact ⟨fun _ => 0,fun _ => rfl,by simp⟩
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    obtain ⟨g,hg,he⟩ := ih hs (fun j => (x j-x i)⁻¹*(y j-y i))
    refine ⟨_,prepend hg (y i) (x i),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with h|h
    · subst j
      grind
    · have hne : x j-x i ≠ 0 := by
        intro hz
        have hji := hx j i (by grind)
        exact hi (hji ▸ h)
      rw [he j h,← Semiring.mul_assoc,show (x j-x i)*(x j-x i)⁻¹ = 1 by grind]
      grind

theorem coordinates (x : Fin 7 → F) (hx : ∀ i j, x i = x j → i = j) (y : Fin 7 → F) :
    ∃ a b c d e f g : F, ∀ i, y i = poly a b c d e f g (x i) := by
  obtain ⟨p,hp,he⟩ := interpolate x hx [0,1,2,3,4,5,6] (by decide) y
  change Horner 7 p at hp
  obtain ⟨a,p₁,h₀,b,p₂,h₁,c,p₃,h₂,d,p₄,h₃,e,p₅,h₄,f,p₆,h₅,g,p₇,h₆,h₇⟩ := hp
  change ∀ t, p₇ t = 0 at h₇
  refine ⟨a,b,c,d,e,f,g,?_⟩
  intro i
  have hm : ∀ j : Fin 7, j ∈ ([0,1,2,3,4,5,6] : List (Fin 7)) := by decide
  rw [← he i (hm i),h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  unfold poly
  grind

end Septic.SurfaceRoots
