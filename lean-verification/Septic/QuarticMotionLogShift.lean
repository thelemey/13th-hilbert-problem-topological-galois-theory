import Septic.QuarticMotionDiskPower
import Septic.QuarticMotionSheetDescent

/-! Записка 62. §9. Масштабирование разности любых двух логарифмов одной точки. -/
namespace Septic.QuarticMotion
open Function Set Topology
open scoped Classical
variable {m : ℕ}

theorem power_kills_shifts (hm : 0 < m) : KillsShifts expThree (dilate hm) m := by
  intro a b hab
  let c (i : Fin 3) := b.val i - a.val i
  have hc (i : Fin 3) : Complex.exp (c i) = 1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
      (congrArg (fun z : punctured => z.val i) hab.symm)
  have hr (i : Fin 3) : (c i).re = 0 := by
    rw [← Real.exp_eq_one_iff,← Complex.norm_exp,hc,norm_one]
  let τ (u : logTube) : logTube :=
    ⟨fun i => u.val i + c i,fun i => by rw [Complex.add_re,hr,add_zero]; exact u.property i⟩
  refine ⟨τ,?_,?_,?_,?_⟩
  · exact (continuous_pi fun i =>
      ((continuous_apply i).comp continuous_subtype_val).add continuous_const).subtype_mk _
  · intro u
    have hu : (fun i => u.val i - c i) ∈ logTube := by
      intro i
      rw [Complex.sub_re,hr,sub_zero]
      exact u.property i
    exact ⟨⟨_,hu⟩,Subtype.ext (funext fun i => sub_add_cancel _ _)⟩
  · intro z
    apply Subtype.ext
    funext i
    change Complex.exp (z.val i + c i) = Complex.exp (z.val i)
    rw [Complex.exp_add,hc,mul_one]
  have hi (n : ℕ) (u : logTube) (i : Fin 3) :
      (τ^[n] u).val i = u.val i + n • c i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      change (τ^[n] u).val i + c i = _
      rw [ih,add_assoc,succ_nsmul]
  apply Subtype.ext
  funext i
  rw [hi]
  change m • a.val i + m • (b.val i - a.val i) = m • b.val i
  rw [← smul_add,add_comm,sub_add_cancel]

end Septic.QuarticMotion
