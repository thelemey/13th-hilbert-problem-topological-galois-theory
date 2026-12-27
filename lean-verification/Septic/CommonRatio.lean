import Septic.RelationRatio
import Septic.PencilExtension
import Septic.ThetaKernel

/-! Записка 41, лемма 5. Исключаем одну строку особой матрицы.
Получаются две дроби из квадратичных полиномов с общим значением
вне базы. Деление производится лишь после проверки знаменателей. -/
namespace Septic
open IntermediateField Submodule

variable {E M : Type} [Field E] [Field M] [Algebra E M]

def RatioIn (U : Submodule E M) (z : M) : Prop :=
  ∃ q ∈ U, q ≠ 0 ∧ q*z ∈ U

def CommonRatio (E : Type) [Field E] [Algebra E M] (x y : M) : Prop :=
  ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧
    RatioIn (quadPlane E x) z ∧ RatioIn (quadPlane E y) z

theorem common_in_spans {p r : Fin 3 → M} {v : Fin 3 → E}
    (P Q : Submodule E M) (hp : LinearIndependent E p) (hr : r ≠ 0)
    (hm : ∀ i, p i ∈ P) (hn : ∀ i, r i ∈ Q) (hv : v ≠ 0)
    (he : ∑ i, p i * r i = 0) (hf : ∑ i, algebraMap E M (v i) * r i = 0) :
    ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧ RatioIn P z ∧ RatioIn Q z := by
  obtain ⟨i,j,hij,hj,hz⟩ := ratio_outside hp hr he
  obtain ⟨l,hil,_,hs⟩ := third_index (M := M) hij
  let d (a : Fin 3) := algebraMap E M (v l)*p a - algebraMap E M (v a)*p l
  have hd (a : Fin 3) : d a ∈ P :=
    by simpa only [d,Algebra.smul_def] using P.sub_mem (P.smul_mem (v l) (hm a)) (P.smul_mem (v a) (hm l))
  refine ⟨_,hz,⟨d i,hd i,pivot_ne hp hv hf hil hj hs,?_⟩,
    ⟨r j,hn j,hj,by rw [mul_div_cancel₀ _ hj]; exact hn i⟩⟩
  have hh : d i * (r i / r j) = -d j := by
    rw [← mul_div_assoc,div_eq_iff hj]
    rw [hs] at he hf
    unfold d
    linear_combination algebraMap E M (v l) * he - p l * hf
  rw [hh]
  exact P.neg_mem (hd j)

theorem low_power_mem (E : Type) [Field E] [Algebra E M] (x : M) (i : Fin 3) :
    x^i.val ∈ quadPlane E x := by
  apply subset_span
  fin_cases i <;> simp

theorem common_of_singular {x y : M}
    (hx : LinearIndependent E (fun i : Fin 3 => x^i.val))
    (hy : LinearIndependent E (fun i : Fin 3 => y^i.val))
    (hs : SingularRelation E x y) : CommonRatio E x y := by
  obtain ⟨U,hu,hd,h⟩ := hs
  obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let r (i : Fin 3) := ∑ j : Fin 3, U i j • y^j.val
  have hr : r ≠ 0 := by
    intro hz
    apply hu
    ext i j
    exact Fintype.linearIndependent_iff.mp hy (U i) (congrFun hz i) j
  apply common_in_spans _ _ hx hr (low_power_mem E x) _ hv
  · change (∑ i, ∑ j, U i j • (x^i.val * y^j.val)) = 0 at h
    simpa only [r,Finset.mul_sum,mul_smul_comm] using h
  · simp only [← Algebra.smul_def]
    simp only [r,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul]
    have hh : ∑ i, v i * U i j = 0 := congrFun he j
    rw [hh,zero_smul]
  · intro i
    exact (quadPlane E y).sum_mem fun j _ => (quadPlane E y).smul_mem _ (low_power_mem E y j)

end Septic
