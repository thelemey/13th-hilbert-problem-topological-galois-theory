import Septic.TimesSpan

/-! Записка 48. Проверка принадлежности базе по семи равным
координатам и спуск квадратного отношения с прямой. -/
namespace Septic
open Module
open scoped TensorProduct
variable {E A M : Type} [Field E] [Field A] [Field M] [Algebra E A] [Algebra E M]
    (σ : Label ↪ (A →ₐ[E] M))

theorem line_multiple {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] {W : Submodule E V}
    (hd : finrank E W = 1) {u v : V} (hu : u ∈ W) (hn : u ≠ 0) (hv : v ∈ W) :
    ∃ c : E, c • u = v := by
  have he : Submodule.span E {u} = W := by
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    rw [finrank_span_singleton hn,hd]
  exact Submodule.mem_span_singleton.mp (he.symm ▸ hv)

theorem slots_nonzero {z : A} (hz : z ≠ 0) (i) : slots σ z i ≠ 0 :=
  (map_ne_zero_iff _ (σ i).injective).mpr hz

theorem slots_one : slots σ 1 = 1 := funext fun i => map_one (σ i)

variable [FiniteDimensional E A] (hd : finrank E A = 7)
include hd

theorem equal_slots {u : A} {r : M} (h : ∀ i, slots σ u i = r) :
    ∃ a : E, algebraMap E A a = u := by
  have hm : slots σ u ∈ splitSpan σ (Submodule.span E {(1:A)}) := by
    have hh := slots_mem σ (show (1:A) ∈ Submodule.span E {(1:A)} from
      Submodule.subset_span (by simp))
    have he : slots σ u = r • slots σ 1 := funext fun i => by simp [slots_one,h]
    rw [he]
    exact Submodule.smul_mem _ _ hh
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((slots_mem_iff σ hd).mp hm)
  exact ⟨a,by simpa only [Algebra.smul_def,mul_one] using ha⟩

theorem line_descent {W : Submodule E A} (hw : finrank E W = 1)
    {z h : A} (hz : z ≠ 0) (hh : h ∈ W) (hn : h ≠ 0)
    {v : Label → M} (hv : v ∈ splitSpan σ W) {r : M} (hr : r ≠ 0)
    (he : ∀ i, v i ^ 2 = r*slots σ z i) :
    ∃ a : E, algebraMap E A a = h^2/z := by
  obtain ⟨c,hc⟩ := line_multiple ((splitSpan_rank σ hd W).trans hw) (slots_mem σ hh)
    (show slots σ h ≠ 0 from fun e => slots_nonzero σ hn 0 (congrFun e 0)) hv
  have hf (i) : c^2 * slots σ h i ^ 2 = r * slots σ z i := by
    rw [← mul_pow,show c * slots σ h i = v i from congrFun hc i,he]
  have hc' : c ≠ 0 := by
    intro hh'
    exact mul_ne_zero hr (slots_nonzero σ hz 0) (by rw [← hf,hh']; ring)
  apply equal_slots σ hd (r := r / c^2)
  intro i
  rw [slots,map_div₀,map_pow]
  apply (div_eq_div_iff (slots_nonzero σ hz i) (pow_ne_zero _ hc')).mpr
  rw [mul_comm]
  exact hf i

end Septic
