import Septic.CostLinearize

/-! Записка 60. §4. Единственность подъёма и вложение всех нормированных решений в группу перестановок. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {u v : Fin m → M} {x y : Fin n → M}
    {s t : Fin (m+1) → M} {e : Fin m ⊕ Fin r ≃ Fin n}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

variable [CharZero (Resid V)]

theorem lift_unique (hx : ∀ i, Reduces V (x i) (grid (Resid V) e i)) (hr : 0 < r)
    (hs : Sol x s) (ht : Sol x t)
    (hw : Sol (grid (Resid V) e) w) (hz : Sol (grid (Resid V) e) z)
    (h₁ : ∀ j, Reduces V (s j) (w j)) (h₂ : ∀ j, Reduces V (t j) (z j))
    (he : ∀ i, headValues w i = headValues z i) : s = t := by
  by_contra hn
  have hd : ∃ j, s j - t j ≠ 0 := by simpa [sub_eq_zero,funext_iff] using hn
  obtain ⟨c,b,_,hb,i,hi⟩ := integral_coordinates V (fun j => s j - t j) hd
  have h₀ := hb 0
  rw [hs.1,ht.1,sub_self,mul_zero] at h₀
  have heq (j) : cut w (grid (Resid V) e j) = cut z (grid (Resid V) e j) := by
    obtain ⟨a|a,rfl⟩ := e.surjective j
    · rw [grid_left];exact he a
    rw [grid_right,cut_zero,cut_zero,hw.1,hz.1]
  have hb' (j) : Reduces V (c*(cut s (x j)-cut t (x j))) (cut b (grid (Resid V) e j)) := by
    simpa only [cut_scale,cut_sub] using cut_reduce hb (hx j)
  have hc : b = 0 := by
    apply grid_linear hw hr (h₀.unique (Reduces.zero V))
    apply moments_linear hs.2 ht.2 (fun j => cut_reduce h₁ (hx j)) _ hb'
    intro j
    rw [heq j]
    exact cut_reduce h₂ (hx j)
  exact hi (congrFun hc i)

abbrev Solutions (x : Fin n → M) (m : ℕ) := {s : Fin (m+1) → M // Sol x s}

theorem label_solutions (hx : ∀ i, Reduces V (x i) (grid (Resid V) e i))
    (hr : 0 < r) (s : Solutions x m) :
    ∃ f : Solutions x m → Equiv.Perm (Fin m), Function.Injective f := by
  choose w hw h₁ using fun t : Solutions x m => t.property.reduce hx
  choose f hf using fun t => (hw t).special.permute (hw s).special
    ((hw t).special.injective hr)
  refine ⟨f,fun a b hab => Subtype.ext ?_⟩
  apply lift_unique hx hr a.property b.property (hw a) (hw b) (h₁ a) (h₁ b)
  intro i
  rw [← hf a i,← hf b i,hab]

theorem count_solutions [IsAlgClosed M] {k : Type} [Field k] [CharZero k] [Algebra k M]
    (hi : AlgebraicIndependent k x) (e : Fin m ⊕ Fin r ≃ Fin n) (hr : 0 < r) :
    Nonempty (Solutions x m) ∧ Nonempty (Solutions x m ↪ Equiv.Perm (Fin m)) := by
  obtain ⟨V,hV,hx⟩ := grid_place hi e
  obtain ⟨s,hs⟩ := sol_exists hx
  obtain ⟨f,hf⟩ := label_solutions hx hr ⟨s,hs⟩
  exact ⟨⟨⟨s,hs⟩⟩,⟨⟨f,hf⟩⟩⟩

end Septic.Cost
