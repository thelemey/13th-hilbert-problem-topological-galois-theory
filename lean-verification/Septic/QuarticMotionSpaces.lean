import Septic.QuarticMotionSecond

/-! Записка 62. §5. Представление классов по модулю констант и линейные оболочки обоих ядер. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

open Submodule

noncomputable def centered (x : Label → M) (P : M[X]) := P - C (eval (x 0) P)

noncomputable def space (x : Label → M) (S : M[X] → Prop) : Submodule M M[X] :=
  span M (centered x '' {P | S P})

theorem centered_ne (x : Label → M) (hp : 0 < P.natDegree) : centered x P ≠ 0 := by
  intro h
  have hh := congrArg natDegree (sub_eq_zero.mp h)
  rw [natDegree_C] at hh
  exact hp.ne' hh

theorem centered_pair (x : Label → M) (B P : M[X]) (r t d : M) :
    centered x (C r * B + C t * P + C d) = r • centered x B + t • centered x P := by
  simp only [centered,eval_add,eval_mul,eval_C,map_add,map_mul,smul_eq_C_mul]
  ring

theorem centered_affine (x : Label → M) (B : M[X]) (r d : M) :
    centered x (C r * B + C d) = r • centered x B := by
  simp only [centered,eval_add,eval_mul,eval_C,map_add,map_mul,smul_eq_C_mul]
  ring

theorem space_pair {S : M[X] → Prop}
    (h : ∀ Q, S Q ↔ ∃ r t d : M, Q = C r * B + C t * P + C d) (x : Label → M) :
    space x S = span M {centered x B,centered x P} := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨Q,hQ,rfl⟩
    obtain ⟨r,t,d,rfl⟩ := (h Q).mp hQ
    exact mem_span_pair.mpr ⟨r,t,(centered_pair x B P r t d).symm⟩
  apply span_le.mpr
  rintro T (rfl|ht)
  · exact subset_span ⟨B,(h B).mpr ⟨1,0,0,by simp⟩,rfl⟩
  rw [Set.mem_singleton_iff] at ht
  exact subset_span ⟨P,(h P).mpr ⟨0,1,0,by simp⟩,ht.symm⟩

theorem space_line {S : M[X] → Prop}
    (h : ∀ Q, S Q ↔ ∃ r d : M, Q = C r * B + C d) (x : Label → M) :
    space x S = span M {centered x B} := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨Q,hQ,rfl⟩
    obtain ⟨r,d,rfl⟩ := (h Q).mp hQ
    exact mem_span_singleton.mpr ⟨r,(centered_affine x B r d).symm⟩
  exact span_le.mpr (Set.singleton_subset_iff.mpr (subset_span ⟨B,(h B).mpr ⟨1,0,by simp⟩,rfl⟩))

end Septic.QuarticMotion
