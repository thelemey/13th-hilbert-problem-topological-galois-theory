import Septic.UnorderedField
import Septic.CrossBounds
import Septic.TensorPair

/-! Записка 44, §9. Инварианты неупорядоченной конфигурации.
Коэффициенты одного многочлена фиксируются при любой перенумерации,
а двойные отношения алгебраичны над порождённым ими полем. -/
namespace Septic
open IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {y : Label → Ω}

def allCross (y : Label → Ω) (r : Label × Label × Label × Label) :=
  cross y r.1 r.2.1 r.2.2.1 r.2.2.2

noncomputable abbrev invariantCross (F : Type) [Field F] [Algebra F Ω] (y : Label → Ω) :=
  unorderedField F (allCross y)

theorem invariantCross_le (F : Type) [Field F] [Algebra F Ω] (hy : Function.Injective y) :
    invariantCross F y ≤ crossField F y := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨n,rfl⟩
  exact points_coeff_mem (y := allCross y) (fun _ => cross_mem F hy _ _ _ _) n

theorem normalized_algebraic (F : Type) [Field F] [Algebra F Ω] (y : Label → Ω) (i : Label) :
    IsAlgebraic (invariantCross F y) (normalized y i) :=
  unordered_algebraic F (allCross y) (i,0,1,2)

theorem fix_invariantCross (σ : Ω ≃ₐ[F] Ω) (e : Equiv.Perm Label)
    (h : ∀ i, σ (y i) = y (e i)) {a : Ω} (ha : a ∈ invariantCross F y) : σ a = a := by
  let μ := e.prodCongr (e.prodCongr (e.prodCongr e))
  have he (r) : σ.toRingEquiv.toRingHom (allCross y r) = allCross y (μ r) := by
    change σ (allCross y r) = _
    simp [allCross,cross,μ,h]
  apply tensor_eq_on_adjoin σ.toRingEquiv.toRingHom (RingHom.id Ω) (F := F)
    (fun z => σ.commutes z) _ (⟨a,ha⟩ : invariantCross F y)
  rintro _ ⟨n,rfl⟩
  exact points_invariant _ μ he n

end Septic
