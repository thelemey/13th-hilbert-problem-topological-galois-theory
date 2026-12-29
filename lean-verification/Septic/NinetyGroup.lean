import Septic.NinetyFive

/-! Записка 52. Полная геометрическая группа Галуа семилистного отображения. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Equiv MulAction
variable [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M]

variable [CharZero k] (hl : Parameter l) (h : CurveField k M) (hs : Transcendental k s)
    (hp : sevenPolynomial z = poly (algebraMap k M l) s) (hi : Function.Injective z)
include hl h hs hp hi

theorem full : group k s z = A7 :=
  le_antisymm (group_le hl hp hi)
    (full_of_five (transitive h hs hp hi) (five hl h hs hp hi))

theorem galois (hgen : adjoin k⟮s⟯ (Set.range z) = ⊤) :
    ∃ ρ : A7 ≃* (M ≃ₐ[k⟮s⟯] M), ∀ g i, ρ g (z i) = z (g • i) := by
  have he := full hl h hs hp hi
  have hr (g : A7) : ∃ σ : M ≃ₐ[k⟮s⟯] M, ∀ i, σ (z i) = z (g • i) :=
    member.mp (show (g : Perm Label) ∈ group k s z by rw [he]; exact g.property)
  choose σ hσ using hr
  let φ : A7 →* (M ≃ₐ[k⟮s⟯] M) := {
    toFun := σ
    map_one' := label_ext hgen (fun i => (hσ 1 i).trans (congrArg z (one_smul A7 i)))
    map_mul' := fun g u => label_ext hgen fun i => by
      change σ (g*u) (z i) = σ g (σ u (z i))
      rw [hσ,hσ,hσ,mul_smul] }
  have hin : Function.Injective φ := by
    intro g u hu
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact hi ((hσ g i).symm.trans ((DFunLike.congr_fun
      (show σ g = σ u from hu) (z i)).trans (hσ u i)))
  have hon : Function.Surjective φ := by
    intro τ
    obtain ⟨p,hp',ht⟩ := permuting hp hi τ
    rw [he] at hp'
    exact ⟨⟨p,hp'⟩,label_ext hgen fun i => (hσ ⟨p,hp'⟩ i).trans (ht i).symm⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hin,hon⟩,hσ⟩

end Septic.Ninety
