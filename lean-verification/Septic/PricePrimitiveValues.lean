import Septic.CostSeparate
import Mathlib.Algebra.Module.Submodule.Union

/-! Записка 58. §4. Разделяющая функция в алгебре над бесконечным полем. -/
namespace Septic.Price
open Cost
open scoped Classical
variable {D M G : Type} [Field D] [Field M] [Algebra D M] [Finite G]

theorem primitive_values [Infinite D] (R : Subalgebra D (G → M)) (hs : Distinguishes R.val) :
    ∃ w ∈ R, Function.Injective w := by
  let I := {p : G × G // p.1 ≠ p.2}
  let T (p : I) : Submodule D R :=
    { carrier := {u | u.val p.val.1 = u.val p.val.2}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a.val _ = a.val _ at ha
        change b.val _ = b.val _ at hb
        change a.val p.val.1 + b.val p.val.1 = a.val p.val.2 + b.val p.val.2
        rw [ha,hb]
      smul_mem' := by
        intro c a ha
        change a.val _ = a.val _ at ha
        change c • a.val p.val.1 = c • a.val p.val.2
        rw [ha] }
  have hn (p : I) : T p ≠ ⊤ := by
    obtain ⟨a,ha⟩ := hs _ _ p.property
    intro he
    have hh : a ∈ T p := by rw [he];trivial
    exact ha hh
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T hn
  exact ⟨w.val,w.property,fun a b he => Classical.byContradiction fun hn => hw ⟨(a,b),hn⟩ he⟩

theorem primitive_map [Infinite D] {R : Type} [CommRing R] [Algebra D R]
    (f : R →ₐ[D] (G → M)) (hs : Distinguishes f) :
    ∃ w ∈ f.range, Function.Injective w := by
  apply primitive_values
  intro i j hij
  obtain ⟨a,ha⟩ := hs i j hij
  exact ⟨f.rangeRestrict a,ha⟩

end Septic.Price
