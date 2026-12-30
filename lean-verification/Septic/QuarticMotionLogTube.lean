import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-! Записка 62. §9. Пространство логарифмов произведения трёх проколотых дисков. -/
namespace Septic.QuarticMotion
open Function Set Topology
open scoped Classical

def logTube : Set (Fin 3 → ℂ) := {u | ∀ i, (u i).re < 0}

def punctured : Set (Fin 3 → ℂ) := {z | ∀ i, z i ≠ 0 ∧ ‖z i‖ < 1}

theorem log_open : IsOpen logTube := by
  have he : logTube = ⋂ i : Fin 3, {u : Fin 3 → ℂ | (u i).re < 0} := by
    ext u
    simp [logTube]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (Complex.continuous_re.comp (continuous_apply i)) continuous_const

theorem log_convex : Convex ℝ logTube := by
  have hh : Convex ℝ {z : ℂ | z.re < 0} :=
    convex_halfSpace_lt (.mk Complex.add_re Complex.smul_re) _
  intro u hu v hv a b ha hb he i
  exact hh (hu i) (hv i) ha hb he

theorem log_nonempty : logTube.Nonempty :=
  ⟨fun _ => -1,fun i => by simp⟩

instance log_contractible : ContractibleSpace logTube :=
  log_convex.contractibleSpace log_nonempty

instance log_locally : LocPathConnectedSpace logTube := log_open.locPathConnectedSpace

noncomputable def expThree : C(logTube, punctured) where
  toFun u := ⟨fun i => Complex.exp (u.val i),fun i =>
    ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp,Real.exp_lt_one_iff]; exact u.property i⟩⟩
  continuous_toFun := (continuous_pi fun i =>
    Complex.continuous_exp.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

theorem exp_onto : Surjective expThree := by
  intro z
  have hh : (fun i => Complex.log (z.val i)) ∈ logTube := by
    intro i
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr (z.property i).1) (z.property i).2
  exact ⟨⟨_,hh⟩,Subtype.ext (funext fun i => Complex.exp_log (z.property i).1)⟩

theorem exp_quotient : IsQuotientMap expThree := by
  have h : IsOpenMap (Pi.map (fun _ : Fin 3 => Complex.exp)) :=
    IsOpenMap.piMap (fun _ => Complex.isOpenMap_exp) (by simp)
  have he : IsOpenMap expThree :=
    (h.restrict log_open).codRestrict (fun u => (expThree u).property)
  exact he.isQuotientMap expThree.continuous exp_onto

end Septic.QuarticMotion
