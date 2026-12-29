import Septic.PencilZeros

/-! Записка 49, §6. Сечение на квартике имеет ровно восемь нулей.
Касательные независимы во всех восьми точках, в том числе при v=0. -/
namespace Septic.Diagram.PencilNorm
open Polynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {a b c : M}
    {x t : Label → M} {A U W : Form M} {z : Row M} {r v : M}

noncomputable def jacobian (A W : Form M) (r v : M) :=
  2*v*((derivative (evenPoly A W)).eval r + v*(derivative (oddPoly A W)).eval r) +
    (derivative (coverPoly (branchQuartic A))).eval r * (oddPoly A W).eval r

theorem transverse (hp : OnSection A W r v) (hs : (derivative (normPoly A W)).eval r ≠ 0) :
    jacobian A W r v ≠ 0 := by
  have he : (derivative (normPoly A W)).eval r = -(oddPoly A W).eval r * jacobian A W r v := by
    simp only [normPoly,map_sub,derivative_mul,derivative_pow,eval_sub,eval_add,eval_mul,
      eval_pow,eval_C,cover_eval,← hp.1,eq_neg_of_add_eq_zero_left hp.2,jacobian]
    norm_num
    ring
  exact right_ne_zero_of_mul (he ▸ hs)

theorem marked_on_section (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) :
    let A := member U W (z i)
    OnSection A W (residualX U W) (alongT A (residualX U W) (residualY U W)) ∧
    ∀ m, OnSection A W (x m) (alongT A (x m) (t m)) := by
  intro A
  obtain ⟨hl,hr⟩ := residual_pair hx h.left h.right h.resultant h.minor
  obtain ⟨h₀,h₁⟩ := section_zero h hx i
  refine ⟨⟨?_,h₀⟩,fun m => ⟨?_,h₁ m⟩⟩
  · rw [cover_equation _ _ (residualY U W)]
    simp [A,atPair_member,hl,hr]
  · rw [cover_equation _ _ (t m)]
    simp [A,atPair_member,h.left.points,h.right.points]

variable [CharZero M] [IsAlgClosed M]

theorem eight (hi : AlgebraicIndependent k ![a,b,c]) (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) (r v : M) :
    let A := member U W (z i)
    OnSection A W r v ↔
      (r = residualX U W ∧ v = alongT A (residualX U W) (residualY U W)) ∨
      ∃ m, r = x m ∧ v = alongT A (x m) (t m) := by
  intro A
  obtain ⟨h₀,h₁⟩ := marked_on_section h hx i
  constructor
  · intro hp
    have hr := on_norm hp
    have hs := norm_simple hi h hx i hr
    rcases (norm_roots h hx i r).mp hr with he | ⟨m,he⟩
    · subst r
      exact Or.inl ⟨rfl,unique_sheet hp hs h₀.2⟩
    · subst r
      exact Or.inr ⟨m,rfl,unique_sheet hp hs (h₁ m).2⟩
  · rintro (⟨rfl,rfl⟩ | ⟨m,rfl,rfl⟩)
    · exact h₀
    · exact h₁ m

theorem eight_transverse (hi : AlgebraicIndependent k ![a,b,c]) (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) (hp : OnSection (member U W (z i)) W r v) :
    jacobian (member U W (z i)) W r v ≠ 0 ∧ (oddPoly (member U W (z i)) W).eval r ≠ 0 := by
  have hs := norm_simple hi h hx i (on_norm hp)
  exact ⟨transverse hp hs,odd_ne (on_norm hp) hs⟩

end Septic.Diagram.PencilNorm
