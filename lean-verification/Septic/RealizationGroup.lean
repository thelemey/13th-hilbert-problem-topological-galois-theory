import Septic.TripleGroup
import Septic.RootLabels

/-! Записка 39, §1. Группа перестановок семи корней, реализуемых
автоморфизмами алгебраически замкнутого поля над коэффициентами. -/
namespace Septic
open Equiv MulAction

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def motions (k : Type) [Field k] [Algebra k Ω]
    (a b c : Ω) (x : Label → Ω) : Subgroup (Perm Label) where
  carrier := {g | ∃ σ : Ω ≃ₐ[k] Ω, (σ a = a ∧ σ b = b ∧ σ c = c) ∧ ∀ i, σ (x i) = x (g i)}
  one_mem' := ⟨1,⟨rfl,rfl,rfl⟩,fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨σ,⟨ha,hb,hc⟩,hx⟩ ⟨τ,⟨ua,ub,uc⟩,ux⟩
    exact ⟨σ*τ,⟨(congrArg σ ua).trans ha,(congrArg σ ub).trans hb,(congrArg σ uc).trans hc⟩,
      fun i => (congrArg σ (ux i)).trans (hx (h i))⟩
  inv_mem' := by
    rintro g ⟨σ,⟨ha,hb,hc⟩,hx⟩
    refine ⟨σ.symm,⟨σ.symm_apply_eq.mpr ha.symm,σ.symm_apply_eq.mpr hb.symm,
      σ.symm_apply_eq.mpr hc.symm⟩,?_⟩
    intro i
    rw [σ.symm_apply_eq,hx,Perm.apply_inv_self]

omit [Field Ω] in
theorem perm_of_preserves (hx : Function.Injective x) (σ : Ω → Ω)
    (hi : Function.Injective σ) (hm : ∀ i, ∃ j, x j = σ (x i)) :
    ∃ g : Perm Label, ∀ i, σ (x i) = x (g i) := by
  choose p hp using hm
  have hh : Function.Injective p := by
    intro i j h
    apply hx
    apply hi
    rw [← hp,← hp,h]
  exact ⟨Equiv.ofBijective p ⟨hh,Finite.surjective_of_injective hh⟩,fun i => (hp i).symm⟩

theorem perm_of_roots (hx : RootLabels a b c x) (σ : Ω ≃ₐ[k] Ω)
    (hs : σ a = a ∧ σ b = b ∧ σ c = c) :
    ∃ g : Perm Label, ∀ i, σ (x i) = x (g i) := by
  apply perm_of_preserves hx.inj σ σ.injective
  intro i
  apply hx.all
  simpa [f,hs.1,hs.2.1,hs.2.2] using congrArg σ (hx.roots i)

variable [CharZero Ω] [IsAlgClosed Ω]

theorem septic_three_transitive (h : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3) :
    IsMultiplyPretransitive (motions k a b c x) Label 3 := by
  constructor
  intro u v
  obtain ⟨σ,hs,hm⟩ := move_septic_triple h hx.roots hx.inj ht u v
  obtain ⟨g,hg⟩ := perm_of_roots hx σ hs
  refine ⟨⟨g,σ,hs,hg⟩,?_⟩
  apply Function.Embedding.ext
  intro i
  exact hx.inj ((hg (u i)).symm.trans (hm i))

theorem even_motion (h : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3) :
    A7 ≤ motions k a b c x := by
  letI := septic_three_transitive h hx ht
  exact alternating_of_triple _

end Septic
