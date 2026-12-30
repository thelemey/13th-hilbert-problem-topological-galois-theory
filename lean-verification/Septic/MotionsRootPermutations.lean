import Septic.MotionsBaseAction

/-! Записка 61. §6. Выбор группы проективного фактора как точного образа действия на корнях. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k E H : Type} [Field k] [Field E] [Group H] [Algebra k E]
    {σ : H →* (E ≃ₐ[k] E)} {n m d : ℕ} {x : Fin n → E} {f : E[X]}

theorem root_permutations (hi : Function.Injective x) (hs : ∀ s i, ∃ j, σ s (x i) = x j) :
    ∃ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ s, ∃ g : G, ∀ i, σ s (x i) = x (g.val i)) ∧
      ∀ g : G, ∃ s, ∀ i, σ s (x i) = x (g.val i) := by
  choose v hv using hs
  have hinj (s : H) : Function.Injective (v s) := by
    intro i j he
    exact hi ((σ s).injective (by rw [hv,hv,he]))
  let p (s : H) := Equiv.ofBijective (v s) ⟨hinj s,Finite.injective_iff_surjective.mp (hinj s)⟩
  let r : H →* Equiv.Perm (Fin n) := {
    toFun := p
    map_one' := by
      apply Equiv.ext
      intro i
      apply hi
      change x (v 1 i) = x i
      rw [← hv,map_one]
      rfl
    map_mul' := fun a b => by
      apply Equiv.ext
      intro i
      apply hi
      change x (v (a*b) i) = x (v a (v b i))
      rw [← hv,← hv,← hv,map_mul]
      rfl }
  refine ⟨r.range,fun s => ⟨⟨r s,s,rfl⟩,hv s⟩,?_⟩
  rintro ⟨g,s,rfl⟩
  exact ⟨s,hv s⟩

end Septic.Motions
