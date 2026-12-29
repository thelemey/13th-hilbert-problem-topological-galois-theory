import Septic.HasseCriterion
import Septic.FrobeniusAssembly
import Mathlib.LinearAlgebra.Alternating.Curry

/-! Записка 55. §3. Две свёртки кососимметрической матрицы, заданные определителями порядков 2 и 7. -/
namespace Septic.HasseWitt
open Finset Matrix Frobenius
open scoped Classical
variable {M N : Type} [Field M] [Field N] {four : Bool}
    {W : Label → Label → M} {i j : Label}

def unitRow (M : Type) [Field M] (i : Label) : Label → M := fun j => if i = j then 1 else 0

def pairRows (i j : Label) (v : Fin 2 → Label → M) : Matrix (Fin 2) (Fin 2) M :=
  of fun a b => v a (![i,j] b)

def fullRows (i j : Label) (v : Fin 4 → Label → M) : Matrix Label Label M :=
  of (vecCons (fun _ => 1) (vecCons (unitRow M i) (vecCons (unitRow M j) v)))

def trailing (F : (Label → M) [⋀^Label]→ₗ[M] M) (i j : Label) : TestForm M true :=
  ((F.curryLeft (fun _ => 1)).curryLeft (unitRow M i)).curryLeft (unitRow M j)

theorem trailing_apply (F : (Label → M) [⋀^Label]→ₗ[M] M) (i j : Label) (v : Fin 4 → Label → M) :
    trailing F i j v = F (fullRows i j v) := rfl

noncomputable def kernelMinor (M : Type) [Field M] (i j : Label) :
    (four : Bool) → TestForm M four
  | false => detRowAlternating.compLinearMap (LinearMap.pi fun b =>
      (LinearMap.proj (![i,j] b) : (Label → M) →ₗ[M] M))
  | true => trailing detRowAlternating i j

theorem kernel_pair (i j : Label) (v : Fin 2 → Label → M) :
    kernelMinor M i j false v = v 0 i * v 1 j - v 0 j * v 1 i :=
  det_fin_two (pairRows i j v)

theorem kernel_full (i j : Label) (v : Fin 4 → Label → M) :
    kernelMinor M i j true v = (fullRows i j v).det := by
  have he : kernelMinor M i j true = trailing detRowAlternating i j := rfl
  rw [he,trailing_apply]

noncomputable def contraction (W : Label → Label → M) (four : Bool) : TestForm M four :=
  ∑ i, ∑ j, W i j • kernelMinor M i j four

theorem eval_alt_sum {α : Type} (s : Finset α) (F : α → TestForm M four)
    (v : Positions four → Label → M) :
    (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,sum_insert h,AlternatingMap.add_apply,ih]

theorem contraction_apply (W : Label → Label → M) (four : Bool)
    (v : Positions four → Label → M) :
    contraction W four v = ∑ i, ∑ j, W i j * kernelMinor M i j four v := by
  simp only [contraction,eval_alt_sum,AlternatingMap.smul_apply,smul_eq_mul]

theorem map_full (f : M →+* N) (i j : Label) (v : Fin 4 → Label → M) :
    f.mapMatrix (fullRows i j v) = fullRows i j (fun a l => f (v a l)) := by
  ext a b
  fin_cases a <;> simp [fullRows,unitRow,apply_ite f]

theorem kernel_natural (f : M →+* N) (i j : Label) (four : Bool)
    (v : Positions four → Label → M) :
    f (kernelMinor M i j four v) = kernelMinor N i j four (fun a l => f (v a l)) := by
  cases four
  · rw [kernel_pair,kernel_pair,map_sub,map_mul,map_mul]
  rw [kernel_full,kernel_full,f.map_det]
  exact congrArg Matrix.det (map_full f i j v)

end Septic.HasseWitt
