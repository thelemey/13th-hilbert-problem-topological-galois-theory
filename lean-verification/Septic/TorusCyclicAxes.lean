import Septic.TorusPrimeAxes
import Septic.TorusFourierInverse
import Septic.TorusOddSylow

/-! Записка 57. §4. Разложение инерции по сдвигам независимых циклов в полном базисе Фурье. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n p m t : ℕ} [NeZero p] (e : Fin n ≃ Tracks p m t)
    (χ : RootCharacter k p) {x : Fin n → Ω}

theorem spectrum_axes {W : Weight n} (hs : ∀ (M : Type) [Field M] [CharZero M]
    (x : Fin n → M) (b : Shifts p m), W.eval (x ∘ roll e b) = W.eval x) :
    PrimeAxes χ W m := by
  intro M _ _ _ x _ hi
  let s (j : Fin m) := e.symm (.inl (j,1))
  refine ⟨spectrum e χ x,s,spectrum_field e χ x,?_⟩
  intro b
  let u := Multiplicative.ofAdd b
  obtain ⟨g,hg⟩ := W.realize hi (roll e u) (hs M x u)
  let f := g.toAlgHom.restrictScalars k
  have he : f ∘ x = x ∘ roll e u := funext hg
  have hf (j : Fin m) (r : ZMod p) :
      g (frequency e χ x j r) = algebraMap k M (χ.val (r * b j)) * frequency e χ x j r := by
    change f _ = _
    rw [frequency_map,he,frequency_shift]
    rfl
  refine ⟨g,?_,?_⟩
  · intro i
    obtain ⟨⟨j,r⟩|l,rfl⟩ := e.symm.surjective i
    · rw [spectrum_block,map_pow,hf,mul_pow,← map_pow,χ.pow_eq_one,map_one,one_mul]
    have ht : spectrum e χ x (e.symm (.inr l)) = x (e.symm (.inr l)) := by simp [spectrum]
    rw [ht,map_pow,hg,roll_tail]
  intro j
  unfold s
  rw [spectrum_block,hf,one_mul]

theorem roll_even (ho : Odd p) (b : Shifts p m) : (roll e b).sign = 1 := by
  change (rotations e b).sign = 1
  exact Equiv.Perm.mem_alternatingGroup.mp (rotations_even e ho b)

theorem prime_oriented_axes (ho : Odd p) : PrimeAxes χ (orientation 7) (7/p) := by
  obtain ⟨e⟩ := primeTracks p
  apply spectrum_axes e χ
  intro M _ _ z b
  apply orientation_even
  exact roll_even e ho b

end Septic.Torus
