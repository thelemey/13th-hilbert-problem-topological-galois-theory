import Septic.QuarticMotionPlane
import Septic.QuarticMotionPrimitive

/-! Записка 62. §4. Точное описание первого ядра в пространстве многочленов до константы. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}

/-- Производная вектора значений Q представлена многочленом A. -/
def Represents (D : Derivation k M M) (x : Label → M) (Q A : M[X]) : Prop :=
  ∀ i, D (values x Q i) = values x A i

def First (D : Derivation k M M) (x : Label → M) (Q : M[X]) : Prop :=
  Q.natDegree ≤ 4 ∧ ∃ A : M[X], A.natDegree ≤ 4 ∧ Represents D x Q A

def Second (D : Derivation k M M) (x : Label → M) (Q : M[X]) : Prop :=
  Q.natDegree ≤ 4 ∧ ∃ A : M[X], First D x A ∧ Represents D x Q A

theorem Second.first (h : Second D x Q) : First D x Q := by
  obtain ⟨hd,A,hA,he⟩ := h
  exact ⟨hd,A,hA.1,he⟩

theorem only_one (hi : Function.Injective x) (hA : A.natDegree ≤ 4) (hP : P.natDegree ≤ 4)
    (h : Represents D x Q A) (h' : Represents D x Q P) : A = P := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    rw [eval_sub,sub_eq_zero]
    exact (h i).symm.trans (h' i)
  rw [Fintype.card_fin]
  exact ((natDegree_sub_le _ _).trans (max_le hA hP)).trans_lt (by decide)

theorem combination (hB : B.natDegree ≤ 4) (hP : P.natDegree ≤ 4) (b c d : M) :
    (C b * B + C c * P + C d).natDegree ≤ 4 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hB) ((natDegree_C_mul_le _ _).trans hP)))
    (by simp))

variable [CharZero M] {a b c : M}

theorem derive_combination (hx : RootLabels a b c x) (hd : ∀ i, D (values x B i) = 0)
    (r t d : M) :
    Represents D x (C r * B + C t * J a b c + C d)
      (C (D r) * B + C (D t) * J a b c + C t * U (D a) (D b) (D c) + C (D d)) := by
  intro i
  simp only [values,eval_add,eval_mul,eval_C,map_add,D.leibniz,smul_eq_mul,
    show D (eval (x i) B) = 0 from hd i,J_motion (hamilton_roots hx i)]
  ring

theorem first_iff (hf : Family k 7 3 (septic a b c)) (hx : RootLabels a b c x)
    (hb : B.natDegree = 4) (hD : D ≠ 0) (hd : ∀ i, D (values x B i) = 0) :
    First D x Q ↔ ∃ r t d : M, Q = C r * B + C t * J a b c + C d := by
  constructor
  · rintro ⟨hQ,A,hA,h⟩
    obtain ⟨t,ht,he⟩ := lambda hf hx.inj (hamilton_roots hx) hb hD hd
    obtain ⟨r,hr⟩ := correction hf hx.inj (hamilton_roots hx) hQ hA h
    exact ⟨r/t,plane hf ht he hb hQ hr (derivative_J a b c)⟩
  rintro ⟨r,t,d,rfl⟩
  refine ⟨combination hb.le (J_degree ..) r t d,_,?_,derive_combination hx hd r t d⟩
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (U_degree ..)))
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hb.le)
    ((natDegree_C_mul_le _ _).trans (J_degree ..)))

end Septic.QuarticMotion
