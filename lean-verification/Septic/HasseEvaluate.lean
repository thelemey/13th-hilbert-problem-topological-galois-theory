import Septic.HasseTriangles
import Septic.HasseCycleParts

/-! Записка 55. §3. Базис клиньев степенных столбцов в настоящей внешней степени. Двойственные координаты. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

noncomputable abbrev Exterior (k : Type) [Field k] (four : Bool) :=
  ↥(⋀[k]^(exteriorSize four) (U k))

variable [CharP k 17] {z : Label → k}

noncomputable def wedge (v : Positions four → Label → k) : Exterior k four :=
  exteriorPower.ιMulti k _ fun a => center k (v a)

noncomputable def test (F : Dual k (Exterior k four)) : TestForm k four :=
  (F.compAlternatingMap (exteriorPower.ιMulti k _)).compLinearMap (center k)

theorem test_apply (F : Dual k (Exterior k four)) (v : Positions four → Label → k) :
    test F v = F (wedge v) := rfl

theorem test_constants (F : Dual k (Exterior k four)) : IgnoresConstants (test F) := by
  intro c v
  have he (a : Positions four) : center k (fun i => c a + v a i) = center k (v a) := by
    change center k ((fun _ => c a) + v a) = _
    rw [map_add,add_eq_right,← LinearMap.mem_ker,center_kernel,Submodule.mem_span_singleton]
    exact ⟨c a,by ext;simp⟩
  simp only [test_apply,wedge,he]

noncomputable def evaluate (z : Label → k) (four : Bool) :
    Dual k (Exterior k four) →ₗ[k] (Parts four → k) :=
  LinearMap.pi fun I => (Module.Dual.eval k (Exterior k four)) (wedge (columns z I))

theorem eval_injective (hz : Function.Injective z) :
    Function.Injective (evaluate z four) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro F he
  have hh : test F = 0 := form_ext hz (test_constants F) fun I => congrFun he I
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hu := DFunLike.congr_fun hh (fun a => (v a).val)
  rw [test_apply,wedge] at hu
  simp only [center_fix] at hu
  exact hu

def labels (k : Type) [Field k] (i : Label) : k := i.val

theorem labels_inj (k : Type) [Field k] [CharP k 17] : Function.Injective (labels k) := by
  intro i j h
  exact Fin.ext (CharP.natCast_injOn_Iio k 17 (x₁:=i.val) (x₂:=j.val)
    (show i.val < 17 by omega) (show j.val < 17 by omega) h)

omit [CharP k 17] in
theorem finite_from_dual {E : Type} [AddCommGroup E] [Module k E]
    (h : Module.Finite k (Dual k E)) : Module.Finite k E :=
  (Module.finite_dual_iff k).mp h

theorem finite_exterior (k : Type) [Field k] [CharP k 17] (four : Bool) :
    Module.Finite k (Exterior k four) :=
  finite_from_dual
    (Module.Finite.of_injective (evaluate (labels k) four) (eval_injective (four:=four) (labels_inj k)))


end Wedges

end Septic.HasseWitt
