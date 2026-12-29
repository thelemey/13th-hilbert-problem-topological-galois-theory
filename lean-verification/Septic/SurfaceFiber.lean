import Septic.RegularCurve
import Septic.SepticSigns
import Septic.RankRise

/-! Записка 51. После выбора подполя степени трансцендентности два поле семи корней имеет размерность один. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M]
    [Algebra E M] [IsScalarTower k E M] [CharZero E]
    {X : Label → M} {C : IntermediateField k E}

theorem surface_fiber [FiniteDimensional E M] (hf : (⊤ : IntermediateField k E).FG)
    (ht : Algebra.trdeg k E = 3) (hd : Algebra.trdeg k C = 2) : CurveField C M := by
  refine ⟨fg_finite_extension (M:=M) (fg_over C hf),?_⟩
  have he := trdeg_add_eq k C (A := M)
  rw [hd,trdeg_algebraic_three ht,add_comm] at he
  apply (Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.nat_lt_aleph0 2)).mp
  norm_num
  exact he

omit [CharZero E] [Algebra k M] [IsScalarTower k E M] in
theorem surface_moves (C : IntermediateField k E) (π : A7 ≃* (M ≃ₐ[E] M))
    (h : PermutesSeven π X) : Moves C X := fun g => ⟨(π g).restrictScalars C,h g⟩

end Septic.Parameters
