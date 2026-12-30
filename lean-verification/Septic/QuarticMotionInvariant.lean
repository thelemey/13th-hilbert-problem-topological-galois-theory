import Septic.QuarticMotionSpaces
import Septic.QuarticMotionFlat

/-! Записка 62. §5. Условие устойчивости второго ядра и аффинность производной. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

open Module Submodule

def Invariant (D : Derivation k M M) (x : Label → M) : Prop :=
  ∀ Q : M[X], Second D x Q → ∃ A : M[X], Second D x A ∧ Represents D x Q A

theorem invariant_line (h : ∀ Q, Second D x Q ↔ ∃ r d : M, Q = C r * B + C d)
    (hb : ∀ i, D (values x B i) = 0) : Invariant D x := by
  intro Q hQ
  obtain ⟨r,d,rfl⟩ := (h Q).mp hQ
  refine ⟨_,(h _).mpr ⟨D r,D d,rfl⟩,fun i => ?_⟩
  simp only [values,eval_add,eval_mul,eval_C,map_add,D.leibniz,smul_eq_mul,
    show D (eval (x i) B) = 0 from hb i]
  ring

theorem one_generator {S : M[X] → Prop} (hu : finrank M (space x S) = 1)
    (hp : S P) (hd : 0 < P.natDegree) (hq : S Q) :
    ∃ r d : M, Q = C r * P + C d := by
  let V := space x S
  let p : V := ⟨centered x P,subset_span ⟨P,hp,rfl⟩⟩
  let q : V := ⟨centered x Q,subset_span ⟨Q,hq,rfl⟩⟩
  have hn : p ≠ 0 := fun h => centered_ne x hd (congrArg Subtype.val h)
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' p hn).mp hu q
  have he : r • centered x P = centered x Q := congrArg Subtype.val hr
  refine ⟨r,eval (x 0) Q - r * eval (x 0) P,?_⟩
  rw [map_sub,map_mul]
  simp only [centered,smul_eq_C_mul] at he
  linear_combination -he

theorem invariant_flat (hu : finrank M (space x (Second D x)) = 1)
    (h : Invariant D x) (hp : Second D x P) (hd : 0 < P.natDegree) :
    Flat D (values x P) := by
  obtain ⟨A,hA,hrep⟩ := h P hp
  obtain ⟨r,d,rfl⟩ := one_generator hu hp hd hA
  refine ⟨r,d,fun i => ?_⟩
  rw [hrep i]
  simp only [values,eval_add,eval_mul,eval_C]

end Septic.QuarticMotion
