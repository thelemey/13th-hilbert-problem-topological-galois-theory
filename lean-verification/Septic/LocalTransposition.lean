import Septic.BranchCount
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.Perm.Basic

/-! Реализация транспозиции на полном наборе формальных ветвей.
Для несоединяющихся ветвей меткой служит постоянный коэффициент. -/
namespace Septic.Curve
open PowerSeries

variable {m : ℕ}

def interchange (m : ℕ) : Equiv.Perm (Slots m) := Equiv.swap none (some none)

theorem local_transposition (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (hm : 0 < m) :
    ∃ r : Slots m → k⟦X⟧, Function.Injective r ∧
      (∀ i, r i^(m+2) - r i^2 + X^2 = 0) ∧ (∀ i, evalNegHom (r i) = r (interchange m i)) := by
  letI : NeZero (m : k) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k m
  have hp (i : Fin m) : (ζ^i.val)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  have hn (i : Fin m) : ζ^i.val ≠ 0 := by
    intro he
    have hh := hp i
    simp [he,zero_pow hm.ne'] at hh
  choose v hv hc using (fun i : Fin m => unramified hm _ (hp i))
  obtain ⟨b,hb,hb₀,hb'⟩ := ramified k hm
  let r : Slots m → k⟦X⟧ := fun
    | none => b
    | some none => evalNegHom b
    | some (some i) => v i
  have hi : Function.Injective r := by
    rintro (_|(_|i)) (_|(_|j)) he
    · rfl
    · exact (hb' he.symm).elim
    · exact (hn j ((hc j).symm.trans ((congrArg constantCoeff he.symm).trans hb₀))).elim
    · exact (hb' he).elim
    · rfl
    · exact (hn j ((hc j).symm.trans ((congrArg constantCoeff he.symm).trans
        ((flip_constant b).trans hb₀)))).elim
    · exact (hn i ((hc i).symm.trans ((congrArg constantCoeff he).trans hb₀))).elim
    · exact (hn i ((hc i).symm.trans ((congrArg constantCoeff he).trans
        ((flip_constant b).trans hb₀)))).elim
    · have he' := (hc i).symm.trans ((congrArg constantCoeff he).trans (hc j))
      rw [show i = j from Fin.ext (hζ.pow_inj i.isLt j.isLt he')]
  have hr : ∀ i, r i^(m+2) - r i^2 + X^2 = 0 := by
    rintro (_|(_|i))
    · exact hb
    · exact flip_root hb
    · exact hv i
  refine ⟨r,hi,hr,?_⟩
  rintro (_|(_|i))
  · rw [interchange,Equiv.swap_apply_left]
  · rw [interchange,Equiv.swap_apply_right]
    exact flip_involutive b
  · rw [interchange,Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    change evalNegHom (v i) = v i
    obtain ⟨(_|(_|j)),he⟩ := trinomial_exhaustive hm hi hr (flip_root (hv i))
    · exact (hn i ((hc i).symm.trans ((flip_constant _).symm.trans
        ((congrArg constantCoeff he.symm).trans hb₀)))).elim
    · exact (hn i ((hc i).symm.trans ((flip_constant _).symm.trans
        ((congrArg constantCoeff he.symm).trans ((flip_constant _).trans hb₀))))).elim
    · have hj := (hc j).symm.trans ((congrArg constantCoeff he).trans
        ((flip_constant _).trans (hc i)))
      have hji : j = i := Fin.ext (hζ.pow_inj j.isLt i.isLt hj)
      subst j
      exact he.symm

end Septic.Curve
