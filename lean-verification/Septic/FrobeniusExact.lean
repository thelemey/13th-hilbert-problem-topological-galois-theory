import Septic.FrobeniusDifferential

/-! Записка 54. §5. Точные дифференциалы и интегрирование всех степеней разделяющего параметра ниже 16. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {B : IntermediateField k R}
open Finset
variable {d : Derivation k R R} {v : Valuation R ℤᵐ⁰} {π : R}
open KaehlerDifferential Ninety
open scoped KaehlerDifferential
variable {ω η : Ω[R⁄k]}
variable (h : CurveField k R) (hx : x ∉ pBase k R)

omit [CharP R 17] [IsAlgClosed k] in
theorem Exact.zero : Exact (0 : Ω[R⁄k]) := ⟨0,map_zero _⟩

omit [CharP R 17] [IsAlgClosed k] in
theorem Exact.add (ha : Exact ω) (hb : Exact η) : Exact (ω+η) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a+b,map_add _ _ _⟩

omit [CharP R 17] [IsAlgClosed k] in
theorem Exact.sub (ha : Exact ω) (hb : Exact η) : Exact (ω-η) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a-b,map_sub _ _ _⟩

omit [CharP R 17] [IsAlgClosed k] in
theorem exact_sum {ι : Type} (I : Finset ι) (W : ι → Ω[R⁄k]) (h : ∀ i ∈ I, Exact (W i)) :
    Exact (∑ i ∈ I, W i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty];exact Exact.zero
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [IsAlgClosed k] in
theorem Exact.scale (ha : Exact ω) (b : R) : Exact (b^17 • ω) := by
  obtain ⟨a,rfl⟩ := ha
  refine ⟨b^17*a,test_equal fun d => ?_⟩
  rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,d.leibniz,derivative_power,smul_zero,add_zero]

omit [IsAlgClosed k] in
theorem early_power (k : Type) [Field k] [Algebra k R] (x : R) {i : ℕ} (hi : i < 16) :
    Exact (x^i • D k R x) := by
  have hn : (↑(i+1) : R) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff R 17]
    omega
  refine ⟨x^(i+1) / ↑(i+1),test_equal fun d => ?_⟩
  have hz : d (↑(i+1) : R) = 0 := by
    rw [← map_natCast (algebraMap k R),d.map_algebraMap]
  rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D,d.leibniz_div,hz,d.leibniz_pow,
    Nat.add_sub_cancel,nsmul_eq_mul]
  simp only [smul_eq_mul,mul_zero,sub_zero]
  field_simp

include h hx
theorem split_form (ω : Ω[R⁄k]) : ∃ b : R, Exact (ω - (b^17*x^16) • D k R x) := by
  obtain ⟨d,hd⟩ := normalized_derivation h hx
  obtain ⟨b,hb⟩ := decomposition h hx (d.liftKaehlerDifferential ω)
  refine ⟨b 16,?_⟩
  rw [normalized_evaluation h hd ω,hb,show 17 = 16+1 from rfl,sum_range_succ,add_smul,
    add_sub_cancel_right,sum_smul]
  apply exact_sum
  intro i hi
  rw [mul_smul]
  exact (early_power k x (mem_range.mp hi)).scale (b i)

end Septic.Frobenius
