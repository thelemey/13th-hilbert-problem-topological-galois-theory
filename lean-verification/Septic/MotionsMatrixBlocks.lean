import Septic.MotionsJoinedRows

/-! Записка 61. §6. Выделение двух столбцов в уравнениях общих гиперплоскостей. -/
namespace Septic.Motions
open Finset IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] [Fintype I] [Fintype J]
    {A : I × J → M} {p q : J} {v : J → E}

abbrev other (p q : J) := {l : J // l ≠ p ∧ l ≠ q}

def otherBlock (A : I × J → M) (p q : J) (l : I × other p q) := A (l.1,l.2.val)

def slopeBlock (A : I × J → M) (q : J) (i : I) := A (i,q)

def remaining (v : J → E) (p q : J) (l : other p q) := v l.val / v p

def Through (A : I × J → M) (v : J → E) : Prop :=
  ∀ i, ∑ j, A (i,j)*algebraMap E M (v j) = 0

theorem split_sum (hpq : q ≠ p) (b : J → M) :
    ∑ j, b j = b p + (b q + ∑ l : other p q, b l.val) := by
  rw [← add_sum_erase _ b (mem_univ p),
    ← add_sum_erase _ b (mem_erase.mpr ⟨hpq,mem_univ q⟩ : q ∈ univ.erase p)]
  rw [sum_subtype _ (p:=fun l => l ≠ p ∧ l ≠ q) (by intro l;simp [and_comm]) b]

omit [Fintype I] in
theorem Through.intercepts (h : Through A v) (hp : v p ≠ 0) (hpq : q ≠ p) (i : I) :
    Septic.Motions.intercepts (slopeBlock A q)
        (rowFunctions (otherBlock A p q) (remaining v p q)) (algebraMap E M (v q/v p)) i =
      -A (i,p) := by
  have hn := (map_ne_zero (algebraMap E M)).mpr hp
  have he := h i
  rw [split_sum hpq] at he
  rw [Septic.Motions.intercepts,intercept,Algebra.algebraMap_self,RingHom.id_apply,
    RingHom.id_apply,rowFunctions]
  apply mul_right_cancel₀ hn
  rw [add_mul,sum_mul,mul_assoc,map_div₀,div_mul_cancel₀ _ hn,neg_mul]
  have hs (l : other p q) :
      otherBlock A p q (i,l) * algebraMap E M (remaining v p q l) * algebraMap E M (v p) =
        A (i,l.val) * algebraMap E M (v l.val) := by
    rw [remaining,mul_assoc,map_div₀,div_mul_cancel₀ _ hn];rfl
  simp only [hs,slopeBlock]
  rw [add_comm]
  exact eq_neg_of_add_eq_zero_right he

end Septic.Motions
