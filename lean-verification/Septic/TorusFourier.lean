import Septic.TorusCycles
import Septic.TorusCyclicChar
import Septic.TorusFullAction

/-! Записка 57. §4. Координаты Фурье на блоках и преобразование по характерам. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n p m t : ℕ} [NeZero p] (e : Fin n ≃ Tracks p m t)
    (χ : RootCharacter k p) {x : Fin n → Ω}

noncomputable def frequency (x : Fin n → Ω) (j : Fin m) (r : ZMod p) :=
  ∑ a : ZMod p, algebraMap k Ω (χ.val (-(r*a))) * x (e.symm (.inl (j,a)))

theorem frequency_map {M : Type} [Field M] [Algebra k M] (f : Ω →ₐ[k] M)
    (x : Fin n → Ω) (j : Fin m) (r : ZMod p) :
    f (frequency e χ x j r) = frequency e χ (f ∘ x) j r := by
  simp only [frequency,map_sum,map_mul,f.commutes,Function.comp_apply]

theorem frequency_shift (x : Fin n → Ω) (j : Fin m) (r : ZMod p) (b : Shifts p m) :
    frequency e χ (x ∘ roll e b) j r =
      algebraMap k Ω (χ.val (r*b.toAdd j)) * frequency e χ x j r := by
  unfold frequency
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (b.toAdd j))
    (fun a => algebraMap k Ω (χ.val (-(r*a))) * x (e.symm (.inl (j,a)))),mul_sum]
  apply sum_congr rfl
  intro a _
  rw [Function.comp_apply,roll_cycle,Equiv.coe_addRight,← mul_assoc,← map_mul,← χ.add,
    show r * b.toAdd j + -(r * (a + b.toAdd j)) = -(r*a) by ring]

noncomputable def signals (x : Fin n → Ω) (i : Fin n) : Ω :=
  match e i with
  | .inl (j,a) => algebraMap k Ω (χ.val a) * frequency e χ x j 1
  | .inr l => l.val

theorem signal_cycle (x : Fin n → Ω) (j : Fin m) (a : ZMod p) :
    signals e χ x (e.symm (.inl (j,a))) =
      algebraMap k Ω (χ.val a) * frequency e χ x j 1 := by simp [signals]

theorem signal_tail (x : Fin n → Ω) (l : Fin t) :
    signals e χ x (e.symm (.inr l)) = l.val := by simp [signals]

theorem signals_map {M : Type} [Field M] [Algebra k M] (f : Ω →ₐ[k] M)
    (x : Fin n → Ω) : f ∘ signals e χ x = signals e χ (f ∘ x) := by
  funext i
  obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
  · rw [Function.comp_apply,signal_cycle,map_mul,f.commutes,frequency_map,signal_cycle]
  rw [Function.comp_apply,signal_tail,map_natCast,signal_tail]

theorem signals_equivariant (x : Fin n → Ω) (b : Shifts p m) :
    signals e χ (x ∘ roll e b) = signals e χ x ∘ roll e b := by
  funext i
  obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
  · rw [Function.comp_apply,roll_cycle,signal_cycle,signal_cycle,frequency_shift,one_mul,
      χ.add,map_mul,mul_assoc]
  rw [Function.comp_apply,roll_tail,signal_tail,signal_tail]

end Septic.Torus
