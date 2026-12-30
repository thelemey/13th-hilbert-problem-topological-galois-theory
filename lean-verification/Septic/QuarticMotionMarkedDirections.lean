import Septic.QuarticMotionMarkedRange
import Septic.QuarticMotionBig
import Septic.DifferentialCriterion

/-! Записка 62. §6. Две независимые координаты дают размеченный касательный базис. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}
variable {π : (Label → M) →ₗ[M] (Label → M)} {y : Label → M}

variable [CharZero M]

theorem marked_directions (h₀ : y 0 = 0) (h₁ : y 1 = 1) {s : Fin 2 → Label}
    (h : AlgebraicIndependent k (y ∘ s)) :
    ∃ (D E : Derivation k M M) (p q : M) (t : Fin 4 ↪ Label),
      Marked t (y - p • (D ∘ y) - q • (E ∘ y)) 1 ∧
      Marked t (D ∘ y) 2 ∧ Marked t (E ∘ y) 3 := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  have ha : d 0 (y (s 0)) = 1 := hd 0 0
  have hb : d 1 (y (s 0)) = 0 := hd 0 1
  have hc : d 0 (y (s 1)) = 0 := hd 1 0
  have he : d 1 (y (s 1)) = 1 := hd 1 1
  let t := ![(0:Label),1,s 0,s 1]
  have hv (l : Fin 4) : d 0 (y (t l)) = if l = 2 then 1 else 0 := by
    fin_cases l <;> simp [t,h₀,h₁,ha,hc]
  have hw (l : Fin 4) : d 1 (y (t l)) = if l = 3 then 1 else 0 := by
    fin_cases l <;> simp [t,h₀,h₁,hb,he]
  let u := y - y (s 0) • (d 0 ∘ y) - y (s 1) • (d 1 ∘ y)
  have hu (l : Fin 4) : u (t l) = if l = 1 then 1 else 0 := by
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,hv,hw]
    fin_cases l <;> simp [t,h₀,h₁]
  have ht : Function.Injective t := by
    intro l m hl
    have hu' := congrArg u hl
    have hv' := congrArg (fun i => d 0 (y i)) hl
    have hw' := congrArg (fun i => d 1 (y i)) hl
    simp only [hu,hv,hw] at hu' hv' hw'
    fin_cases l <;> fin_cases m <;> simp at hu' hv' hw' ⊢
  exact ⟨d 0,d 1,_,_,⟨t,ht⟩,hu,hv,hw⟩

end Septic.QuarticMotion
