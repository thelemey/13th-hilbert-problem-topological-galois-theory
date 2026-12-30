import Septic.MotionsFiniteRatioBound
import Septic.MotionsCompleteChart

/-! Записка 61. §8. Доказательство теоремы 2 через дискриминант после выбора одной карты на всех нужных слоях. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {d : ℕ} {i j l : Fin n}

theorem Distinct.avoid_chart (hs : Distinct P Q) (p : M) : Distinct Q (avoid p P Q) := by
  obtain ⟨v,w,hvw⟩ := hs
  refine ⟨v,w,fun h => hvw ?_⟩
  simp only [avoid,eval_sub,eval_mul,eval_C] at h
  linear_combination -h

theorem Family.projective_by_delta [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hn : n.Prime) (hc : IsCoprime P Q) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : d < n) (ha : Frame x P Q i j l) :
    min m (n-1-2*d) ≤ rank k (ratios x P Q i j l) ∧
    min m (n-1-2*d) ≤ projRank k x P Q := by
  letI : CharZero k := RingHom.charZero (algebraMap k M)
  letI : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R:=k))
  obtain ⟨p,_,h₁,h₂,hfin,he⟩ := h.complete_chart hc hp hq ha
  have ht := h.finite_ratio_bound hi hx hn (ha.distinct.avoid_chart (algebraMap k M p))
    (h₁.trans h₂) h₂ hd (fun a ha => hfin a (Or.inr ha))
  unfold rank at ht
  rw [he] at ht
  rw [← ha.rank_eq k hc]
  exact ⟨ht,ht⟩

end Septic.Motions
