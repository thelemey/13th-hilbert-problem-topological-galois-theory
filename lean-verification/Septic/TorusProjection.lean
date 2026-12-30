import Septic.TorusSplitting
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Free

/-! Записка 57. §2. Разложение числа независимых знаков по подгруппе и факторпространству. -/
namespace Septic.Torus
open Module
open scoped Classical
variable {G : Type} [Group G] {n m : ℕ}

structure Projection (G : Type) [Group G] (n : ℕ) where
  p : G → Bits n
  mul : ∀ g h, p (g*h) = p g + p h
  onto : Function.Surjective p

namespace Projection
variable (π : Projection G n)

theorem one : π.p 1 = 0 := by
  have he := π.mul 1 1
  rw [one_mul] at he
  exact add_left_cancel ((add_zero (π.p 1)).trans he).symm

def image (H : Subgroup G) : Submodule (ZMod 2) (Bits n) where
  carrier := {a | ∃ g : H, π.p g.val = a}
  zero_mem' := ⟨1,π.one⟩
  add_mem' := by
    rintro a b ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g*h,π.mul _ _⟩
  smul_mem' := by
    rintro c a ⟨g,rfl⟩
    rcases bit_cases c with rfl|rfl
    · exact ⟨1,π.one.trans (zero_smul _ _).symm⟩
    exact ⟨g,(one_smul _ _).symm⟩

theorem split (H : Subgroup G) :
    ∃ m r, m+r = n ∧
      (∃ q : Projection G m, ∀ g ∈ H, q.p g = 0) ∧
      ∃ s : Projection H r, ∀ g : H, π.p g.val = 0 → s.p g = 0 := by
  let S := π.image H
  let m := finrank (ZMod 2) (Bits n ⧸ S)
  let r := finrank (ZMod 2) S
  let f : (Bits n ⧸ S) ≃ₗ[ZMod 2] Bits m :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  let e : S ≃ₗ[ZMod 2] Bits r :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨m,r,?_,?_,?_⟩
  · have he := S.finrank_quotient_add_finrank
    rw [finrank_pi,Fintype.card_fin] at he
    exact he
  · let q : Projection G m := {
      p := fun g => f (S.mkQ (π.p g))
      mul := fun g h => by rw [π.mul,map_add,map_add]
      onto := f.surjective.comp (S.mkQ_surjective.comp π.onto) }
    refine ⟨q,fun g hg => ?_⟩
    change f (S.mkQ (π.p g)) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero S |>.mpr
      (show π.p g ∈ S from ⟨⟨g,hg⟩,rfl⟩),map_zero]
  · let t (g : H) : S := ⟨π.p g.val,⟨g,rfl⟩⟩
    have hu : Function.Surjective t := by
      intro a
      obtain ⟨g,hg⟩ := a.property
      exact ⟨g,Subtype.ext hg⟩
    let s : Projection H r := {
      p := fun g => e (t g)
      mul := fun g h => by rw [← map_add];exact congrArg e (Subtype.ext (π.mul _ _))
      onto := e.surjective.comp hu }
    exact ⟨s,fun g hg => (congrArg e (show t g = 0 from Subtype.ext hg)).trans (map_zero _)⟩

theorem trivial (h : ∀ g, π.p g = 0) : n = 0 := by
  by_contra hn
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  obtain ⟨g,hg⟩ := π.onto (bit i)
  have he := congrFun (hg.symm.trans (h g)) i
  simp [bit] at he

end Projection

end Septic.Torus
