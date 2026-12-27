import Septic.GenericPencil
import Septic.DiagramTransitivity

/-! Записка 47. Сопряжения, фиксирующие координаты базиса
трансцендентности, сохраняют соответствующие частные производные. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
open IntermediateField Sample

def pullDerivative (σ : M ≃ₐ[k] M) (δ : Derivation k M M) : Derivation k M M where
  toFun x := σ.symm (δ (σ x))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_one_eq_zero' := by simp
  leibniz' _ _ := by simp [Derivation.leibniz,smul_eq_mul]

theorem fixed_derivative [CharZero M] {ι : Type} {v : ι → M}
    (hv : IsTranscendenceBasis k v) (σ : M ≃ₐ[k] M) (δ : Derivation k M M)
    (hs : ∀ i, σ (v i) = v i) (hd : ∀ i, σ (δ (v i)) = δ (v i)) (y : M) :
    σ (δ y) = δ (σ y) := by
  let D := pullDerivative σ δ - δ
  have he : ∀ y ∈ adjoin k (Set.range v), D y = 0 := by
    apply zero_on_generated
    rintro _ ⟨i,rfl⟩
    change σ.symm (δ (σ (v i))) - δ (v i) = 0
    rw [hs,sub_eq_zero,AlgEquiv.symm_apply_eq,hd]
  letI := hv.isAlgebraic_field
  have hz : D y = 0 := zero_on_algebraic (overConstants D _ he) (Algebra.IsAlgebraic.isAlgebraic y)
  exact (σ.symm_apply_eq.mp (sub_eq_zero.mp hz)).symm

theorem directions_fixed [CharZero M] (hd : Directions d a b c T)
    (hv : IsTranscendenceBasis k (Sum.elim T ![a,b,c])) (σ : M ≃ₐ[k] M)
    (ht : ∀ i, σ (T i) = T i) (hp : ∀ i, σ (![a,b,c] i) = ![a,b,c] i)
    (l : Fin 3) (y : M) : σ (d l y) = d l (σ y) := by
  refine fixed_derivative hv σ (d l) (Sum.rec ht hp) ?_ y
  rintro (i|i)
  · simp [hd.stationary]
  · simp [hd.normalized,apply_ite σ]

end Septic.Diagram
