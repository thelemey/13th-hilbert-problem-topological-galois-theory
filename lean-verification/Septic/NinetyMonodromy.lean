import Septic.NinetyDegree
import Septic.NinetyEven

/-! Записка 52. Действие группы Галуа на метках корней. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Equiv

abbrev group (k : Type) [Field k] [Algebra k M] (s : M) (z : Label → M) :=
  motions k⟮s⟯ 0 0 0 z

theorem member {g : Perm Label} : g ∈ group k s z ↔
    ∃ σ : M ≃ₐ[k⟮s⟯] M, ∀ i, σ (z i) = z (g i) := by
  constructor
  · rintro ⟨σ,_,h⟩
    exact ⟨σ,h⟩
  rintro ⟨σ,h⟩
  exact ⟨σ,⟨map_zero _,map_zero _,map_zero _⟩,h⟩

theorem fixes (σ : M ≃ₐ[k⟮s⟯] M) : σ s = s :=
  σ.commutes ⟨s,mem_adjoin_simple_self k s⟩

theorem labels_iff (hp : sevenPolynomial z = poly (algebraMap k M l) s) (t : M) :
    (∃ i, z i = t) ↔ f (algebraMap k M l) t = s := by
  rw [← sub_eq_zero,← eval_poly,← hp]
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,
    prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

theorem root (hp : sevenPolynomial z = poly (algebraMap k M l) s) (i : Label) :
    f (algebraMap k M l) (z i) = s := (labels_iff hp _).mp ⟨i,rfl⟩

theorem permuting (hp : sevenPolynomial z = poly (algebraMap k M l) s)
    (hi : Function.Injective z) (σ : M ≃ₐ[k⟮s⟯] M) :
    ∃ g ∈ group k s z, ∀ i, σ (z i) = z (g i) := by
  have hh (i : Label) : ∃ j, z j = σ (z i) := by
    apply (labels_iff hp _).mpr
    have hu := congrArg (σ.restrictScalars k) (root hp i)
    simpa only [f,map_mul,map_sub,map_one,map_pow,AlgEquiv.commutes,
      AlgEquiv.restrictScalars_apply,fixes σ] using hu
  obtain ⟨g,hg⟩ := perm_of_preserves hi σ σ.injective hh
  exact ⟨g,member.mpr ⟨σ,hg⟩,hg⟩

theorem group_le [CharZero k] [CharZero M] [IsAlgClosed k] (hl : Parameter l)
    (hp : sevenPolynomial z = poly (algebraMap k M l) s) (hi : Function.Injective z) :
    group k s z ≤ A7 := by
  intro g hg
  obtain ⟨σ,hσ⟩ := member.mp hg
  exact even_action hl hp hi (σ.restrictScalars k) (fixes σ) g hσ

end Septic.Ninety
