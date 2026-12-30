import Septic.QuarticMotionScale
import Septic.QuarticMotionJacobian
import Septic.MotionsCritical
import Septic.MotionsHamilton
import Septic.Constants

/-! Записка 62. §3. Для любой пары существует непостоянное отношение разности к входу. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}

variable [CharZero M]

theorem some_moves (hf : Family k 7 3 f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hd : D ≠ 0) : ∃ l, D (x l) ≠ 0 := by
  by_contra! h
  apply hd
  apply hf.trivial
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro l
    rw [root_motion D (hx l),h,mul_zero,neg_zero]
  rw [Fintype.card_fin]
  exact (hf.diff_bound D).trans_lt (by decide)

theorem moving_ratio (hp : ∏ l, x l = -1) (hm : ∃ l, D (x l) ≠ 0) (hw : w ≠ 0) :
    ∃ l, Transcendental (constants D) (w / x l) := by
  have hn : ∀ l, x l ≠ 0 := fun l => prod_ne_zero_iff.mp
    (show (∏ i, x i) ≠ 0 by rw [hp];simp) l (mem_univ _)
  by_contra h
  have h (l : Label) : IsAlgebraic (constants D) (w / x l) :=
    Classical.byContradiction fun ht => h ⟨l,ht⟩
  have hh (l : Label) : D (x l) / x l = D w / w := by
    have hz : D (w / x l) = 0 :=
      zero_on_algebraic (overConstants D (constants D) (fun _ ha => ha)) (h l)
    rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hz
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (inv_ne_zero (hn l))))
    rw [div_eq_div_iff (hn l) hw,mul_comm,← he,mul_comm]
  have hs := differentiate_product D univ hn
  simp only [hp,map_neg,Derivation.map_one_eq_zero,neg_zero,hh,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,neg_one_mul] at hs
  have he : D w / w = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hs.symm)).resolve_left (by norm_num)
  obtain ⟨l,hl⟩ := hm
  exact div_ne_zero hl (hn l) ((hh l).trans he)

theorem pair_parameter (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hij : i ≠ j) :
    ∃ l, Transcendental (constants D) ((x j - x i) / x l) :=
  moving_ratio (input_product hx) (some_moves hf hx.inj (hamilton_roots hx) hd)
    (sub_ne_zero.mpr (hx.inj.ne hij.symm))

end Septic.QuarticMotion
