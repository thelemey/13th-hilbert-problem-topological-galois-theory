import Septic.MovingMate
import Septic.PairMovement
import Septic.PointedPencil

/-! Записка 49, §7. На слое любой пары модулей обе точки 4Qₓ
имеют трансцендентные абсциссы на моделях над полем констант.
Доказательство работает для любого выбора замены Вейерштрасса. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Twist Pointed
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {a b c : M} {x t : Label → M} {U W : Form M} {z : Row M}
    {D : IntermediateField k M}

def MovingFourth (B : IntermediateField k M) (V : WeierstrassCurve M) (r s : M) : Prop :=
  ∃ h : V.toAffine.Nonsingular r s, Transcendental B r ∧
    ∃ (X Y : M) (h' : V.toAffine.Nonsingular X Y),
      Transcendental B X ∧ (4 : ℕ) • Point.some h = Point.some h'

theorem Prepared.four (h : Prepared D x t U W z) (hx : RootLabels a b c x)
    (i l n : Fin 3) (hil : i ≠ l) (hn : n = i ∨ n = l) :
    let B := pairBase k (familyJ U W z i) (familyJ U W z l)
    let Q := centered U W z n
    let V := model (familyJ U W z n)
    let q := ordinate U W z n
    ∀ C : VariableChange M, C • pointed Q = V →
      MovingFourth B V (changeX C (mateX Q)) (changeY C (mateX Q) (mateY Q q)) := by
  intro B Q V q C hc
  obtain ⟨_,hj⟩ := h.full
  have ht := hj.independent.transcendental n
  let j := familyJ U W z n
  have h₀ : j ≠ 0 := fun he => ht (show IsAlgebraic k j by rw [he]; exact isAlgebraic_zero)
  have h₁ : j ≠ 1728 :=
    fun he => ht (show IsAlgebraic k j by rw [he]; exact isAlgebraic_nat 1728)
  letI : (short (j/(1728-j))).IsElliptic := model_elliptic h₀ h₁
  have hb : j ∈ B := by
    let A := k⟮familyJ U W z i,familyJ U W z l⟯
    have hg : j ∈ A := subset_adjoin k _ (by rcases hn with rfl | rfl <;> simp [j])
    exact (algebraicClosure A M).algebraMap_mem (⟨j,hg⟩ : A)
  have hu : IsAlgebraic B (j/(1728-j)) := by
    have he := B.div_mem hb (B.sub_mem (show (1728:M) ∈ B by norm_num) hb)
    exact isAlgebraic_algebraMap (⟨_,he⟩ : B)
  obtain ⟨hq,hne⟩ := h.regular.origin_data hx n
  exact mate_four (h.regular.denominators n).2 (pair_moving (hj.marked i l n hil))
    hq hne hu C hc

theorem Prepared.exists_four [IsAlgClosed M] (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (i l n : Fin 3) (hil : i ≠ l) (hn : n = i ∨ n = l) :
    let B := pairBase k (familyJ U W z i) (familyJ U W z l)
    let Q := centered U W z n
    let V := model (familyJ U W z n)
    let q := ordinate U W z n
    ∃ C : VariableChange M, C • pointed Q = V ∧
      MovingFourth B V (changeX C (mateX Q)) (changeY C (mateX Q) (mateY Q q)) := by
  intro B Q V q
  obtain ⟨_,hj⟩ := h.full
  have ht := hj.independent.transcendental n
  let j := familyJ U W z n
  have h₀ : j ≠ 0 := fun he => ht (show IsAlgebraic k j by rw [he]; exact isAlgebraic_zero)
  have h₁ : j ≠ 1728 :=
    fun he => ht (show IsAlgebraic k j by rw [he]; exact isAlgebraic_nat 1728)
  letI : V.IsElliptic := model_elliptic h₀ h₁
  letI : (pointed Q).IsElliptic := h.regular.centered_elliptic n
  have he : (pointed Q).j = V.j := (h.regular.marked hx n).1.trans (model_j h₁).symm
  obtain ⟨C,hC⟩ := exists_variableChange_of_j_eq (pointed Q) V he
  exact ⟨C,hC,h.four hx i l n hil hn C hC⟩

end Septic.Diagram
