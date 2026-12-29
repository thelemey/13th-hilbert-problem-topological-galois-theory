import Septic.MatchUnique

/-! Записка 50. Три совпадения позволяют взять матрицу над полем определения источников. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
open Quarter

theorem rational_matches (ht : Function.Injective t) (hu : Function.Injective u)
    (ht' : ∀ i, t i ∈ D) (hu' : ∀ i, u i ∈ D) {f : Frame M}
    (hs : 3 ≤ (matched f t u).card) :
    ∃ g : Frame M, matched f t u = matched g t u ∧
      g.a ∈ D ∧ g.b ∈ D ∧ g.c ∈ D ∧ g.e ∈ D := by
  obtain ⟨s,hsub,hc⟩ := exists_subset_card_eq hs
  let T : Label → D := fun i => ⟨_,ht' i⟩
  let U : Label → D := fun i => ⟨_,hu' i⟩
  have htD : Function.Injective T := fun i j he => ht (congrArg D.val he)
  have huD : Function.Injective U := fun i j he => hu (congrArg D.val he)
  obtain ⟨p,hp⟩ := match_three htD huD hc
  let g : Frame M := ⟨p.a,p.b,p.c,p.e,p.determinant M⟩
  refine ⟨g,match_unique ht hc hsub ?_,p.a.property,p.b.property,p.c.property,p.e.property⟩
  intro i hi
  rw [mem_matched]
  have hh := mem_matched.mp (hp hi)
  unfold Matches at hh
  have he := congrArg D.val hh
  simp only [map_mul,map_add] at he
  exact he

end Septic.Descent
