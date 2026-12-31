import Septic.CurveIndexMultiplierRatio

/-! Записка 04. §2, лемма 3. Сохранение примитивности при автоморфизме, перестановке координат и умножении на единицы. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical nonZeroDivisors
variable {R E I : Type} [CommRing R] [IsDomain R] [Field E] [Algebra R E]
    [IsFractionRing R E] [Fintype I] {x y : I → R}

omit [IsDomain R] [Fintype I] in
theorem PrimitiveValues.map (hx : PrimitiveValues x) (e : R ≃+* R) :
    PrimitiveValues (e ∘ x) := by
  intro d hd
  have he : IsUnit (e.symm d) := hx _ fun i => by
    have hh := map_dvd e.symm (hd i)
    rwa [Function.comp_apply,RingEquiv.symm_apply_apply] at hh
  simpa using he.map e

omit [IsDomain R] [Fintype I] in
theorem PrimitiveValues.reorder (hx : PrimitiveValues x) (e : Equiv.Perm I)
    (u : I → R) (hu : ∀ i, IsUnit (u i)) :
    PrimitiveValues (fun i => u i * x (e i)) := by
  intro d hd
  apply hx
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  obtain ⟨r,hr⟩ := hu j
  refine dvd_trans (hd j) ⟨(r⁻¹ : Rˣ).val,?_⟩
  dsimp only
  rw [← hr,mul_right_comm,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

end Septic.CurveIndex
