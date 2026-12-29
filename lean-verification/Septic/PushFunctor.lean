import Septic.ClassTransfer
import Septic.ClassExt

/-! Записка 49, §7. Функториальность прямого образа для вложений и независимость от выбора данных. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {x : M}
    {K N : Type} [Field K] [Field N] [Algebra F K] [Algebra F N]
    {j : M →ₐ[F] K} {i : K →ₐ[F] N}

open Filter

theorem Transfer.push_comp [IsAlgClosed F] [CharZero N] (hN : CurveField F N)
    (c : Transfer j) (b : Transfer i) (d : Transfer (i.comp j)) :
    c.push.comp b.push = d.push := by
  apply pic_ext hN (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  intro w u _ _
  rw [AddMonoidHom.comp_apply,b.pair,c.pair,d.pair,c.lower_comp b d,c.lower_comp b d]

theorem Transfer.push_unique [IsAlgClosed F] [CharZero K] (hK : CurveField F K)
    (c b : Transfer j) : c.push = b.push := by
  apply pic_ext hK (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  intro w u _ _
  rw [c.pair,b.pair,c.over_eq _ (b.lies w),c.over_eq _ (b.lies u)]

theorem Transfer.push_equal [IsAlgClosed F] [CharZero K] (hK : CurveField F K)
    {k : M →ₐ[F] K} (c : Transfer j) (b : Transfer k) (he : j = k) : c.push = b.push := by
  subst k
  exact c.push_unique hK b

end Septic.Pic
