import Septic.NinetyAtLeast
import Septic.NormCombination

/-! Записка 52. Определитель матрицы после нормировки строк в локальном параметре. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}

theorem determinant_value (hv : ∀ i j, Value w (A i j) (C i j)) :
    Value w A.det C.det := by
  rw [det_apply',det_apply']
  apply vsum
  intro σ
  apply vmul _ (vprod univ fun i => hv (σ i) i)
  simpa only [map_intCast] using value_const w (((Equiv.Perm.sign σ : ℤ)) : k)

noncomputable def scaleRows (π : M) (r : ι → ℤ) (A : Matrix ι ι M) : Matrix ι ι M :=
  of fun i j => π^(-r i)*A i j

theorem determinant_order (hn : π ≠ 0) (ho : placeOrder w.val π = 1)
    (ha : A.det ≠ 0) (hc : C.det ≠ 0)
    (hv : ∀ i j, Value w (π^(-r i)*A i j) (C i j)) :
    placeOrder w.val A.det = ∑ i, r i := by
  have hh : Value w (scaleRows π r A).det C.det := determinant_value hv
  unfold Value at hh
  have ht := hh.order_zero ((_root_.map_ne_zero _).mpr hc)
  have he (i : ι) (_ : i ∈ univ) : π^(-r i) ≠ 0 := zpow_ne_zero _ hn
  rw [scaleRows,det_mul_column,order_mul _ (prod_ne_zero_iff.mpr he) ha,order_product _ _ he] at ht
  simp only [order_zpow,ho,mul_one,sum_neg_distrib] at ht
  omega

omit [DecidableEq ι] in
theorem raised_row (hn : π ≠ 0) (ho : placeOrder w.val π = 1)
    (hv : ∀ i j, Value w (π^(-r i)*A i j) (C i j))
    {c : ι → k} (hc : C *ᵥ c = 0) (i : ι) :
    AtLeast w (r i+1) (∑ j, A i j * algebraMap k M (c j)) := by
  have hh := vsum univ fun j => vmul (hv i j) (value_const w (c j))
  have he : ∑ j, C i j * c j = 0 := congrFun hc i
  simp only [he,mul_assoc,← Finset.mul_sum] at hh
  exact AtLeast.raise hn ho hh

theorem saturated_det [IsAlgClosed k] (h : CurveField k M) (ha : A.det ≠ 0)
    (hb : ∀ i j, AtLeast w (r i) (A i j))
    (hs : ∀ c : ι → k, (∀ i, AtLeast w (r i+1) (∑ j, A i j * algebraMap k M (c j))) → c = 0) :
    placeOrder w.val A.det = ∑ i, r i := by
  obtain ⟨t,hn,ho⟩ := uniformizer_order w.property.1
  choose U hu using fun i j => value_exists h ((hb i j).scale ho)
  let C : Matrix ι ι k := of U
  have hv : ∀ i j, Value w (t^(-r i)*A i j) (C i j) := hu
  apply determinant_order hn ho ha _ hv
  intro hz
  obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hc (hs c (raised_row hn ho hv he))

end Septic.Ninety
