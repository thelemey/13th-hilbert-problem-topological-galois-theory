import Septic.CurveIndexSurfaceForms
import Septic.CurveIndexSurfaceInverseData

/-! Записка 04. §7, лемма 4. Обратимая замена столбцов в расширенной матрице линейных форм. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix IntermediateField
open scoped Classical Matrix
variable {k E I : Type} [Field k] [Field E] [Algebra k E] [Fintype I] [DecidableEq I] {r : ℕ}
    {A : Fin r × (Option I ⊕ Fin r) → E} {W : Matrix I I E} {q : Fin r → E}

def cutShift (A : Fin r × (Option I ⊕ Fin r) → E) (q : Fin r → E) (i : Fin r) :=
  ∑ l, A (i,.inr l)*q l

def cutBlock (A : Fin r × (Option I ⊕ Fin r) → E) : Matrix (Fin r) I E :=
  Matrix.of fun i j => A (i,.inl (some j))

def cutCoefficients (A : Fin r × (Option I ⊕ Fin r) → E) (W : Matrix I I E)
    (q : Fin r → E) : Fin r × Option I → E
  | (i,none) => A (i,.inl none) + cutShift A q i
  | (i,some j) => (cutBlock A * W) i j

def cutWithTail (A : Fin r × (Option I ⊕ Fin r) → E) (W : Matrix I I E)
    (q : Fin r → E) : Fin r × (Option I ⊕ Fin r) → E
  | (i,.inl l) => cutCoefficients A W q (i,l)
  | (i,.inr j) => A (i,.inr j)

theorem cut_independent (ha : AlgebraicIndependent k A) (hv : IsUnit W.det)
    (hw : ∀ i j, W i j ∈ (⊥ : IntermediateField k E))
    (hq : ∀ i, q i ∈ (⊥ : IntermediateField k E)) :
    AlgebraicIndependent k (cutCoefficients A W q) := by
  let D := adjoin k (Set.range (cutWithTail A W q))
  have hl : (⊥ : IntermediateField k E) ≤ D := bot_le
  have hm (p) : cutWithTail A W q p ∈ D := subset_adjoin _ _ (Set.mem_range_self p)
  have he (i l) : A (i,.inr l) ∈ D := hm (i,.inr l)
  have hu (i j) : (cutBlock A * W) i j ∈ D := hm (i,.inl (some j))
  have hh : AlgebraicIndependent k (cutWithTail A W q) := by
    apply HasseWitt.independent_generators ha
    rintro ⟨i,(_|j)|l⟩
    · have h₀ : A (i,.inl none) + cutShift A q i ∈ D := hm (i,.inl none)
      have hs : cutShift A q i ∈ D := D.sum_mem fun j _ => D.mul_mem (he i j) (hl (hq j))
      exact (add_sub_cancel_right _ _ : A (i,.inl none) + cutShift A q i - cutShift A q i =
        A (i,.inl none)) ▸ D.sub_mem h₀ hs
    · have hb : (cutBlock A * W * W⁻¹) i j ∈ D :=
        D.sum_mem fun l _ => D.mul_mem (hu i l) (hl (inverse_mem hw l j))
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hv,Matrix.mul_one] at hb
      exact hb
    exact he i l
  apply hh.comp (fun p : Fin r × Option I => (p.1,.inl p.2))
  rintro ⟨i,j⟩ ⟨l,m⟩
  simp

end Septic.CurveIndex
