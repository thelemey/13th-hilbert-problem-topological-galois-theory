import Septic.MotionsReducedChart

/-! Записка 61. §4. Любой образующий поля одной переменной задаётся невырожденной дробно-линейной функцией. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}

theorem generator_linear [CharZero M] [IsAlgClosed Ω] (hz : Transcendental M z)
    (ht : M⟮t⟯ = M⟮z⟯) :
    ∃ a b c d : M, a*d - b*c ≠ 0 ∧ algebraMap M Ω c * z + algebraMap M Ω d ≠ 0 ∧
      t = (algebraMap M Ω a * z + algebraMap M Ω b) /
        (algebraMap M Ω c * z + algebraMap M Ω d) := by
  letI : Infinite M := Infinite.of_injective _ (Nat.cast_injective (R:=M))
  have hm : z ∈ M⟮t⟯ := by rw [ht];exact mem_adjoin_simple_self M z
  have hn : Transcendental M t := by
    intro ha
    letI : Algebra.IsAlgebraic M M⟮t⟯ := isAlgebraic_adjoin_simple ha.isIntegral
    exact hz (IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (R:=M) (⟨z,hm⟩ : M⟮t⟯)))
  obtain ⟨P,Q,hc,hs,he⟩ := reduced_chart hz hn (ht ▸ mem_adjoin_simple_self M t)
  have hd : max P.natDegree Q.natDegree = 1 := by
    rw [← fraction_degree hz hs hc]
    apply IntermediateField.finrank_eq_one_iff.mpr
    apply adjoin_simple_eq_bot_iff.mpr
    apply mem_bot.mpr
    rw [he] at hm
    exact ⟨⟨z,hm⟩,rfl⟩
  have hq := hs.denom hz
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (max_le_iff.mp hd.le).1
  obtain ⟨c,d,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (max_le_iff.mp hd.le).2
  simp only [map_add,map_mul,aeval_C,aeval_X] at hq he
  refine ⟨a,b,c,d,?_,hq,he⟩
  obtain ⟨v,w,hvw⟩ := hs
  intro hh
  apply hvw
  simp only [eval_add,eval_mul,eval_C,eval_X]
  linear_combination (v-w)*hh

end Septic.Motions
