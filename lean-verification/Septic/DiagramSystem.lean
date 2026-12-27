import Septic.DiagramSeven

/-! Записка 47. Семь ведущих столбцов и две свободные координаты
пучка. Существование и единственность решения над кольцом. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]

abbrev Seven (R : Type) := Fin 7 → R

def firstSeven (A : Form R) : Seven R :=
  ![A 0 0,A 0 1,A 0 2,A 1 0,A 1 1,A 1 2,A 2 0]

def pack (u : Seven R) (a b : R) : Form R :=
  ![![u 0,u 1,u 2],![u 3,u 4,u 5],![u 6,a,b]]

omit [CommRing R] in
theorem pack_first (A : Form R) : pack (firstSeven A) (A 2 1) (A 2 2) = A := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

omit [CommRing R] in
theorem first_pack (u : Seven R) (a b : R) : firstSeven (pack u a b) = u := by
  funext i; fin_cases i <;> rfl

structure Fits (x t : Seven R) (a b : R) (A : Form R) : Prop where
  first : A 2 1 = a
  second : A 2 2 = b
  points : ∀ i, atPair A (x i) (t i) = 0

def rhs (x t : Seven R) (a b : R) : Seven R :=
  fun i => -(x i ^ 2 * t i * a + x i ^ 2 * t i ^ 2 * b)

theorem input_expansion (x t : Seven R) (A : Form R) (i : Fin 7) :
    atPair A (x i) (t i) = (inputBlock x t).mulVec (firstSeven A) i -
      rhs x t (A 2 1) (A 2 2) i := by
  simp [inputBlock,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,firstSeven,
    atPair,quad,specialize,transpose,rhs]
  ring

variable {x t : Seven R} {a b : R} {A B : Form R}

theorem Fits.system (h : Fits x t a b A) :
    (inputBlock x t).mulVec (firstSeven A) = rhs x t a b := by
  funext i
  have he := h.points i
  rwa [input_expansion,h.first,h.second,sub_eq_zero] at he

theorem fits_of_unit (h : IsUnit (inputBlock x t).det) (a b : R) :
    ∃ A : Form R, Fits x t a b A := by
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((inputBlock x t).isUnit_iff_isUnit_det.mpr h) (rhs x t a b)
  refine ⟨pack u a b,rfl,rfl,fun i => ?_⟩
  rw [input_expansion,first_pack,hu]
  exact sub_self _

theorem Fits.unique (h : Fits x t a b A) (g : Fits x t a b B)
    (hu : IsUnit (inputBlock x t).det) : A = B := by
  have he := Matrix.mulVec_injective_of_isUnit
    ((inputBlock x t).isUnit_iff_isUnit_det.mpr hu) (h.system.trans g.system.symm)
  exact (pack_first A).symm.trans (by rw [he,h.first,h.second,← g.first,← g.second,pack_first])

end Septic.Diagram
