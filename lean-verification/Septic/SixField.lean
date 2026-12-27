import Septic.DoubleLabel
import Septic.FiveCoordinates

/-! Записка 46. Поле двойных отношений шести меток.
Седьмая позиция l служит свободным местом для удвоения. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}


noncomputable def sixField (k : Type) [Field k] [Algebra k M] (t : Label → M) (l : Label) :=
  IntermediateField.adjoin k {z : M | ∃ a b c d : Label,
    a ≠ l ∧ b ≠ l ∧ c ≠ l ∧ d ≠ l ∧ z = cross t a b c d}

theorem sixField_le (k : Type) [Field k] [Algebra k M]
    (h : ProjectivePair (duplicate t l i) x) (D : IntermediateField k M) (hx : ∀ m, x m ∈ D) :
    sixField k t l ≤ D := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨u,v,w,z,hu,hv,hw,hz,rfl⟩
  obtain ⟨A,B,C,D',hd,he⟩ := h
  have hh : fractional A B C D' ∘ duplicate t l i = x := by
    funext m
    exact (div_eq_iff (he.finite hd m)).mpr ((he m).symm.trans (mul_comm _ _))
  have hg : cross x u v w z = cross t u v w z := by
    rw [← hh,cross_fractional hd (he.finite hd)]
    simp only [cross,duplicate,if_neg hu,if_neg hv,if_neg hw,if_neg hz]
  rw [← hg]
  exact D.div_mem (D.mul_mem (D.sub_mem (hx u) (hx v)) (D.sub_mem (hx w) (hx z)))
    (D.mul_mem (D.sub_mem (hx u) (hx z)) (D.sub_mem (hx w) (hx v)))

theorem sixField_rank (r : Realizes k t) [CharZero k] [CharZero M] [IsAlgClosed k]
    (ht : Function.Injective t) (hr : crossRank k t = 2) (l : Label) :
    2 ≤ Algebra.trdeg k (sixField k t l) := by
  have h : ∀ n : Label, ∃ a b c d i : Label,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ i ∉ ({a,b,c,d} : Finset Label) ∧
      a ≠ n ∧ b ≠ n ∧ c ≠ n ∧ d ≠ n ∧ i ≠ n := by decide
  obtain ⟨a,b,c,d,i,hab,hac,had,hbc,hbd,hcd,hi,ha,hb,hc,hd,hi'⟩ := h l
  have hh := five_rank r ht hr hab hac had hbc hbd hcd hi
  have hm (m : Label) (hn : m ≠ l) : fourFrame t a b c m ∈ sixField k t l := by
    unfold fourFrame
    split
    · exact (sixField k t l).zero_mem
    exact (sixField k t l).inv_mem ((sixField k t l).sub_mem
      (IntermediateField.subset_adjoin k _ ⟨m,a,b,c,hn,ha,hb,hc,rfl⟩) (by simp))
  exact pair_in_field hh (hm i hi') (hm d hd)

end Septic
