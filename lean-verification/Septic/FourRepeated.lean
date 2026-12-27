import Septic.NormalizeFour
import Septic.MovingAlgebraic
import Septic.TripleBalance

/-! Записка 45, §8. Три простые метки и четырёхкратная четвёртая
не дают гамильтоновой конфигурации при свободных двойных отношениях. -/
namespace Septic
open Finset
variable {k M : Type} [Field k] [CharZero k] [Field M] [Algebra k M] [CharZero M]
    {t : Label → M} {a b c i : Label} {A : Finset Label}

omit [CharZero M] in
theorem ProjectivePair.repeated_at {z : Label → M} (h : ProjectivePair t z)
    (A : Finset Label) (i : Label) :
    ProjectivePair (repeated A t (t i)) (repeated A z (z i)) := by
  obtain ⟨a,b,c,d,hn,hg⟩ := h
  refine ⟨a,b,c,d,hn,fun j => ?_⟩
  by_cases hj : j ∈ A
  · simpa only [repeated,if_pos hj] using hg j
  · simpa only [repeated,if_neg hj] using hg i

omit [CharZero M] in
theorem Hamiltonian.pullback {z : Label → M} (h : Hamiltonian z)
    (he : ProjectivePair t z) : Hamiltonian t := by
  obtain ⟨_,a,b,c,d,hd,hn,hx,_⟩ := h
  exact (he.trans (ProjectivePair.fraction hd hn (fun i => rfl))).hamiltonian hx

theorem three_anchor_values (k : Type) [Field k] [CharZero k] [Algebra k M]
    (ht : Function.Injective t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ z : Label → k, ∀ i ∈ ({a,b,c} : Finset Label),
      fourFrame t a b c i = algebraMap k M (z i) := by
  refine ⟨fun i => if i = a then (-2)⁻¹ else if i = b then -1 else 0,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with hi|hi|hi <;> subst i
  · simp [fourFrame,hac,cross,map_ofNat]
  · have hn := mul_ne_zero (sub_ne_zero.mpr (ht.ne hbc)) (sub_ne_zero.mpr (ht.ne hab.symm))
    rw [fourFrame,if_neg hbc,cross,mul_comm (t b-t a),div_self hn]
    norm_num [hab.symm]
  · simp [fourFrame,hac.symm,hbc.symm]

end Septic
