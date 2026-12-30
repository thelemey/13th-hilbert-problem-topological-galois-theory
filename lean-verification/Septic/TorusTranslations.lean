import Septic.TorusAxes
import Septic.TorusBlocks

/-! Записка 57. §2. Получение md независимых знаков из m блоков длины 2ᵈ. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {d m t : ℕ}

variable (e : Fin n ≃ Layout m d t)

theorem walsh_action (b : Fin m → Bits d) (f : Ω →+* Ω)
    (hf : ∀ i, f (x i) = x (translate e b i)) (j : Fin m) (a : Bits d) :
    f (walsh (blocks e x j) a) = signed (pairing a (b j)) (walsh (blocks e x j) a) := by
  rw [← walsh_shift]
  unfold walsh
  rw [map_sum]
  apply sum_congr rfl
  intro u _
  rw [signed_map,blocks,hf,translate_block]
  rfl

theorem axes_squares (b : Fin m → Bits d) (f : Ω →+* Ω)
    (hf : ∀ i, f (x i) = x (translate e b i)) (i : Fin n) :
    f (axes e x i ^ 2) = axes e x i ^ 2 := by
  rw [map_pow]
  obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
  · rw [axes_block,walsh_action e b f hf]
    unfold signed
    split <;> simp
  rw [axes_tail,hf,translate_tail]

theorem axes_signs (b : Fin m → Bits d) (f : Ω →+* Ω)
    (hf : ∀ i, f (x i) = x (translate e b i)) (j : Fin m) (i : Fin d) :
    f (axes e x (e.symm (.inl (j,bit i)))) =
      signed (b j i) (axes e x (e.symm (.inl (j,bit i)))) := by
  rw [axes_block,walsh_action e b f hf,pairing_comm,pairing_bit]

theorem layout_axes (W : Weight n) (k : Type) [Field k]
    (h : ∀ {M : Type} [Field M] (z : Fin n → M) (b : Fin m → Bits d),
      W.eval (z ∘ translate e b) = W.eval z) : Axes k W (m*d) := by
  intro M _ _ _ z _ hi
  let c : Fin (m*d) ≃ Fin m × Fin d := Fintype.equivOfCardEq (by simp)
  let p (l : Fin (m*d)) := e.symm (.inl ((c l).1,bit (c l).2))
  refine ⟨axes e z,p,axes_generate e k z,?_⟩
  intro a
  let b (j : Fin m) (i : Fin d) := a (c.symm (j,i))
  obtain ⟨g,hg⟩ := W.realize hi (translate e b) (h z b)
  let f := g.toRingEquiv.toRingHom
  have hf (i) : f (z i) = z (translate e b i) := hg i
  refine ⟨g,axes_squares e b f hf,fun l => ?_⟩
  have he : b (c l).1 (c l).2 = a l := by simp [b]
  exact (axes_signs e b f hf (c l).1 (c l).2).trans (by rw [he])

end Septic.Torus
