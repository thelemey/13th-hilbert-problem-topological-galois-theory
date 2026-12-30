import Septic.CurveIndexSurfaceAffineMap

/-! Записка 04. §7. Пять столбцов, параметризующих аффинную плоскость сечения. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : M}
    {A : Fin 7 × Option (Option (Fin 7)) → M} {V : Matrix (Fin 7) (Fin 7) M}
    {x : Fin 7 → M} {t : Fin 5 → M}

def fillFour (t : Fin 5 → M) : Fin 7 → M :=
  Fin.addCases (m:=3) (n:=4) (fun _ => 0) (fun i => t i.succ)

def readFour (x : Fin 7 → M) : Fin 5 → M :=
  Fin.cons 1 (fun i : Fin 4 => x (i.natAdd 3))

theorem fill_read (hx : ∀ i : Fin 3, x (i.castAdd 4) = 0) :
    fillFour (readFour x) = x := by
  funext i
  induction i using Fin.addCases (m:=3) (n:=4) with
  | left i => simp [fillFour,hx]
  | right i => simp [fillFour,readFour]

theorem read_fill (ht : t 0 = 1) : readFour (fillFour t) = t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [readFour,ht]
  | succ i => simp [readFour,fillFour]

def fiveSlots : Fin 5 → Option (Option (Fin 7)) :=
  Fin.cases none (fun i : Fin 4 => some (some (i.natAdd 3)))

theorem slots_injective : Function.Injective fiveSlots := by
  exact (show ∀ i j, fiveSlots i = fiveSlots j → i = j by decide)

noncomputable def fiveColumns (A : Fin 7 × Option (Option (Fin 7)) → M)
    (V : Matrix (Fin 7) (Fin 7) M) (q : M) (p : Fin 7 × Fin 5) : M :=
  inverseData A V q (p.1,fiveSlots p.2)

theorem columns_value (A : Fin 7 × Option (Option (Fin 7)) → M)
    (V : Matrix (Fin 7) (Fin 7) M) (q : M) (ht : t 0 = 1) (i : Fin 7) :
    ∑ l, fiveColumns A V q (i,l)*t l = inverseValue A V q (fillFour t) i := by
  rw [Fin.sum_univ_succ,ht,mul_one,inverseValue,Pi.add_apply,Matrix.mulVec,dotProduct,
    Fin.sum_univ_add (a:=3) (b:=4)]
  simp only [fillFour,Fin.addCases_left,mul_zero,sum_const_zero,zero_add,Fin.addCases_right,
    fiveColumns,fiveSlots,Fin.cases_zero,Fin.cases_succ,inverseData]

end Septic.CurveIndex
