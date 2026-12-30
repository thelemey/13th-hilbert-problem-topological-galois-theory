import Septic.TorusCycles
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.GroupTheory.Index

/-! Записка 57. §§2,4. Ранг элементарной абелевой факторгруппы и индекс подгруппы для произвольного простого. -/
namespace Septic.Torus
open Module
open scoped Classical
variable {G : Type} [Group G] {n m : ℕ}

abbrev Columns (q n : ℕ) := Fin n → ZMod q

structure RankMap (q : ℕ) (G : Type) [Group G] (n : ℕ) where
  p : G → Columns q n
  mul : ∀ g h, p (g*h) = p g + p h
  onto : Function.Surjective p

namespace RankMap
variable {q : ℕ} (π : RankMap q G n)

theorem one : π.p 1 = 0 := by
  have he := π.mul 1 1
  rw [one_mul] at he
  exact add_left_cancel ((add_zero (π.p 1)).trans he).symm

theorem power (g : G) (d : ℕ) : π.p (g ^ d) = d • π.p g := by
  induction d with
  | zero => rw [pow_zero,π.one,zero_smul]
  | succ d ih => rw [pow_succ,π.mul,ih,succ_nsmul]

variable [Fact q.Prime]

def image (H : Subgroup G) : Submodule (ZMod q) (Columns q n) where
  carrier := {a | ∃ g : H, π.p g.val = a}
  zero_mem' := ⟨1,π.one⟩
  add_mem' := by
    rintro a b ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g*h,π.mul _ _⟩
  smul_mem' := by
    rintro c a ⟨g,rfl⟩
    refine ⟨g ^ c.val,?_⟩
    change π.p (g.val ^ c.val) = c • π.p g.val
    rw [π.power,← Nat.cast_smul_eq_nsmul (R:=ZMod q),ZMod.natCast_zmod_val]

theorem split (H : Subgroup G) :
    ∃ m r, m+r = n ∧
      (∃ q : RankMap q G m, ∀ g ∈ H, q.p g = 0) ∧
      ∃ s : RankMap q H r, ∀ g : H, π.p g.val = 0 → s.p g = 0 := by
  let S := π.image H
  let m := finrank (ZMod q) (Columns q n ⧸ S)
  let r := finrank (ZMod q) S
  let f : (Columns q n ⧸ S) ≃ₗ[ZMod q] Columns q m :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  let e : S ≃ₗ[ZMod q] Columns q r :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨m,r,?_,?_,?_⟩
  · have he := S.finrank_quotient_add_finrank
    rw [finrank_pi,Fintype.card_fin] at he
    exact he
  · let q : RankMap q G m := {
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
    let s : RankMap q H r := {
      p := fun g => e (t g)
      mul := fun g h => by rw [← map_add];exact congrArg e (Subtype.ext (π.mul _ _))
      onto := e.surjective.comp hu }
    exact ⟨s,fun g hg => (congrArg e (show t g = 0 from Subtype.ext hg)).trans (map_zero _)⟩

omit [Fact q.Prime] in
theorem trivial [Nontrivial (ZMod q)] (h : ∀ g, π.p g = 0) : n = 0 := by
  by_contra hn
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  obtain ⟨g,hg⟩ := π.onto (fun j => if j = i then 1 else 0)
  have he := congrFun (hg.symm.trans (h g)) i
  simp at he

theorem index_dvd (H : Subgroup G)
    (h : ∀ g ∈ H, π.p g = 0) : q^n ∣ H.index := by
  let f : G →* Shifts q n := {
    toFun := fun g => Multiplicative.ofAdd (π.p g)
    map_one' := by rw [π.one];rfl
    map_mul' := fun g h => by rw [π.mul];rfl }
  have hf : Function.Surjective f :=
    (Multiplicative.ofAdd : Columns q n ≃ Shifts q n).surjective.comp π.onto
  have he : H ≤ (⊥ : Subgroup (Shifts q n)).comap f := by
    intro g hg
    change f g ∈ (⊥ : Subgroup (Shifts q n))
    rw [Subgroup.mem_bot]
    exact congrArg Multiplicative.ofAdd (h g hg)
  have hc := Subgroup.index_dvd_of_le he
  rwa [Subgroup.index_comap_of_surjective _ hf,Subgroup.index_bot,
    shifts_card] at hc

end RankMap

end Septic.Torus
