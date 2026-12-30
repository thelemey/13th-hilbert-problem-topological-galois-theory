import Septic.CurveIndexLocalZero

/-! Записка 04. §6. Локальное противоречие для любой нумерации букв. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K : Type} [Field K] {c : Array3 K}
variable [CharZero K]

theorem local_obstruction (hc : SignedArray c)
    (hs : ∀ i j, ∑ l, c l i j = 0)
    (hb : ∀ i, starSum c i = 0) (hp : ∀ x, planeSum c x = 0)
    {t : Perm Label} (ht : IsConj sixPerm t)
    (hf : ∀ i j l, c (t i) (t j) (t l) = -c i j l) :
    ∀ i j l, c i j l = 0 := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp ht
  have hh : LocalSystem (relabel c g) := by
    refine ⟨⟨?_,fun i j l => hc.swap12 _ _ _,fun i j l => hc.swap23 _ _ _⟩,
      ?_,?_,fun i => (star_move _ _ _).trans (hb _),fun x => (plane_move _ _ _).trans (hp _)⟩
    · intro i j l hh
      exact hc.repeats _ _ _ (by simpa only [Apart,ne_eq,g.injective.eq_iff] using hh)
    · intro i j
      exact (Equiv.sum_comp g (fun l => c l (g i) (g j))).trans (hs _ _)
    intro i j l
    simpa only [Perm.mul_apply,Perm.inv_apply_self,relabel] using hf (g i) (g j) (g l)
  intro i j l
  obtain ⟨x,rfl⟩ := g.surjective i
  obtain ⟨y,rfl⟩ := g.surjective j
  obtain ⟨z,rfl⟩ := g.surjective l
  exact hh.zero x y z

end Septic.CurveIndex
