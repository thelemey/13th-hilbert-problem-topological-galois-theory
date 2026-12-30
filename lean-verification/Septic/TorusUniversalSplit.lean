import Septic.TorusUltraTransform
import Septic.TorusGenericTransfer

/-! Записка 57. §5. Универсальность общего уравнения для башен с ограничением на число аргументов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E : IntermediateField k Ω} {d : ℕ}
    {M : Type} [Field M] [Algebra k M] {B : IntermediateField k M} {z : Fin n → M}

def SplitsAt (K : IntermediateField k Ω) (x : Fin n → Ω) (d : ℕ) : Prop :=
  ∃ E, Bounded K E d ∧ ∀ i, x i ∈ E

theorem splitsAt_iff : SplitsAt K x d ↔ ∀ i, x i ∈ closure K d := by
  constructor
  · rintro ⟨E,hE,hx⟩ i
    exact hE.inside (hx i)
  intro h
  obtain ⟨E,hE,hx⟩ := finite_inside (Set.finite_range x) (K:=K) (d:=d)
    (Set.range_subset_iff.mpr h)
  exact ⟨E,hE,Set.range_subset_iff.mp hx⟩

theorem SplitsAt.rebase (h : SplitsAt K x d) (he : K ≤ E) : SplitsAt E x d := by
  obtain ⟨F,hF,hx⟩ := h
  exact ⟨_,hF.rebase he,fun i => (show F ≤ E ⊔ F from le_sup_right) (hx i)⟩

theorem SplitsAt.independent [IsAlgClosed M] (hi : AlgebraicIndependent k x)
    (h : SplitsAt (unorderedField k x) x d) (hj : AlgebraicIndependent k z) :
    SplitsAt (unorderedField k z) z d := by
  rw [← trivial_base k x] at h
  rw [← trivial_base k z]
  obtain ⟨E,⟨u,hu,hr⟩,hx⟩ := h
  obtain ⟨F,hF,hz⟩ := hr.independent _ hi hj hx
  exact ⟨F,⟨u,hu,hF⟩,hz⟩

theorem SplitsAt.specialize_closed [CharZero M] [IsAlgClosed M]
    (hi : AlgebraicIndependent k x) (h : SplitsAt (unorderedField k x) x d)
    (hc : ClosedAt B d) (hz : Function.Injective z) (hb : unorderedField k z ≤ B) :
    ∀ i, z i ∈ B := by
  obtain ⟨L,_,_,_,C,y,hC,hy,he,hf⟩ := Ultra.transform_test hc hb hz
  have hh := splitsAt_iff.mp (h.independent hi hy)
  exact fun i => hf i ((hC.least he) (hh i))

theorem SplitsAt.specialize [CharZero M] [IsAlgClosed M]
    (hi : AlgebraicIndependent k x) (h : SplitsAt (unorderedField k x) x d)
    (hz : Function.Injective z) (hb : unorderedField k z ≤ B) : SplitsAt B z d :=
  splitsAt_iff.mpr (h.specialize_closed hi (closed B d) hz (hb.trans (Bounded.refl B d).inside))

end Septic.Torus
