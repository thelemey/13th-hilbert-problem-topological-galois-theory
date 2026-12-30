import Septic.MotionsMatrixBase
import Septic.MotionsQuotientRankDrop
import Septic.MotionsFullModel
import Septic.MotionsPointAction

/-! Записка 61. §6. Верхняя оценка ранга над исходными константами на поле точки. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {L k E M I J : Type} [Field L] [Field k] [Field E] [Field M]
    [Algebra L E] [Algebra k E] [Algebra L M] [Algebra k M] [Algebra E M]
    [IsScalarTower k E M] [IsScalarTower L E M]
    {A : I × J → k} {z : I → M}
variable {F : Type} [Field F] [Algebra F k] [Algebra F L] [Algebra F M]
    [IsScalarTower F k M] [IsScalarTower F L M]
    {d n e : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) F)} {B : Finset (MvPolynomial T F)}
    {x : Fin n → L} {v : Fin d × T → k} {w : Fin d → M}

theorem power_inner (x : Fin n → L) (w : Fin d → M) :
    let D := adjoin E (Set.range w)
    D.val ∘ combination (powerPlane d (algebraMap L E ∘ x)) (Fin.cons 1 (innerPoint E w)) =
      combination (powerPlane d x) (Fin.cons 1 w) := by
  intro D
  rw [map_combination,power_change]
  rfl

theorem QuotientModel.return_rank [Infinite F] [CharZero M] [IsAlgClosed M]
    (h : QuotientModel G i e T B) (ha : AlgebraicIndependent L (algebraMap k M ∘ v))
    (hw : PlaneCut (powerPlane d x) (algebraMap k M ∘ v) (Fin.cons 1 w)) :
    let y := combination (powerPlane d (algebraMap L E ∘ x)) (Fin.cons 1 (innerPoint E w))
    ∀ a b, y b ≠ y a → d + affRank k y a b ≤ n-2 := by
  intro y a b hb
  let D := adjoin E (Set.range w)
  let r := D.val.restrictScalars k
  have he : r ∘ y = combination (powerPlane d x) (Fin.cons 1 w) := power_inner (E:=E) x w
  have hh : (r ∘ y) b ≠ (r ∘ y) a := r.injective.ne hb
  rw [← mapped_chart r y a b,he]
  rw [he] at hh
  exact (add_le_add (le_refl d) (cutBase_rank (F:=F) (A:=v) (normed _ a b))).trans (h.plane_rank ha hw hh)

end Septic.Motions
