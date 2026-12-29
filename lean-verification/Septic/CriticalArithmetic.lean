import Septic.RegularData
import Septic.CriticalDegree

/-! Записка 51. Переход от поля двух аргументов к текущей ступени и к исходному полю. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {K : Type} [Field K] [Algebra K F]
variable {E Ω : Type} [Field E] [Field Ω] [Algebra K E] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [CharZero K] [Algebra.IsAlgebraic K F]
variable {A : Type} [Field A] [Algebra A E] [Algebra A Ω] [IsScalarTower A E Ω]

set_option maxHeartbeats 850000 in
theorem critical_dvd (A E : Type) [Field A] [Field E] [Algebra A E] [Algebra E Ω]
    [Algebra A Ω] [IsScalarTower A E Ω] (G : Frame Ω) :
    finrank A (criticalField A G) ∣ finrank A E * finrank E (criticalField E G) := by
  let D := criticalField E G
  have he : criticalField A G ≤ D.restrictScalars A := by
    refine adjoin_le_iff.mpr fun x hx => ?_
    exact subset_adjoin E (Set.range (criticalData G)) hx
  have hd := finrank_dvd_of_le_right he
  rw [finrank_mul_finrank A E (criticalField E G)]
  exact hd

namespace Estimates
variable [CharZero F] [IsAlgClosed F] [FiniteDimensional A E]
    (H : Estimates F X i) (h : Descends K F X)
    (hs : RegularFour s) (hl : Located X i (supportFour B s))
    (hc : algebraicClosure K E = ⊥) (j : F →ₐ[K] Ω)
include h hs hl hc

theorem degree_chain :
    let G := movedFrame j.toRingHom B
    finrank E (criticalField E G) = finrank K (criticalField K B) ∧
    finrank K (criticalField K B) ≤ H.N ∧
    finrank A (criticalField A G) ∣ finrank A E * finrank K (criticalField K B) ∧
    finrank A (criticalField A G) ≤ finrank A E * finrank K (criticalField K B) ∧
    finrank A E * finrank K (criticalField K B) ≤ finrank A E * H.N := by
  intro G
  have he := regular_critical hc B j
  obtain ⟨hf,hu⟩ := H.degree_bound h hs hl
  have hd := critical_dvd A E G
  rw [show finrank E (criticalField E G) = _ from he] at hd
  exact ⟨he,hu,hd,Nat.le_of_dvd (Nat.mul_pos finrank_pos finrank_pos) hd,
    Nat.mul_le_mul_left _ hu⟩

theorem arithmetic (lower : let G := movedFrame j.toRingHom B
    6 ∣ finrank A (criticalField A G) ∧ 90 ≤ finrank A (criticalField A G)) :
    6 ∣ finrank A E * finrank K (criticalField K B) ∧
    90 ≤ finrank A E * finrank K (criticalField K B) ∧
    90 ≤ finrank A E * H.N := by
  obtain ⟨_,_,hd,hl',hn⟩ := H.degree_chain (A:=A) h hs hl hc j
  exact ⟨lower.1.trans hd,lower.2.trans hl',lower.2.trans (hl'.trans hn)⟩

end Estimates

end Septic.Parameters
