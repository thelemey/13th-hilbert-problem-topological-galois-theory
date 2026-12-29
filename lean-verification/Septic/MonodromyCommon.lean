import Septic.MonodromySpace
import Septic.MonodromyDescend

/-! Записка 53. Неравенство (6) для двух различных вложений поля кривой в произвольное поле. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}

variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k]
    (h : CurveField k M) (hs : Transcendental k s) (hd : d s ≠ 0) (hn : u ≠ v)

include h hs hd hn

theorem common_bound (hg : 2 ≤ gapGenus k M) :
    finrank k (common d u v s) ≤ (gapGenus k M + 1) / 2 := by
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  letI := (h.regular_dimension hd').1
  let n := finrank k (common d u v s)
  by_cases hh : n ≤ 1
  · change n ≤ _
    omega
  obtain ⟨f,hi,hr,he⟩ := common_basis (d:=d) u v s
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hc := two_common h hs hd hi he (show i ≠ j from fun he => zero_ne_one (congrArg Fin.val he))
  have hl := descend_rank h hc hd hi hr he
  rw [Fintype.card_fin] at hl
  have hu := agreement_bound h hn hc
  omega

theorem difference_bound (hg : 2 ≤ gapGenus k M) :
    gapGenus k M - (gapGenus k M + 1) / 2 ≤
      finrank k (LinearMap.range (forms d u s - forms d v s)) := by
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  obtain ⟨_,he⟩ := h.regular_dimension hd'
  have hb := (forms d u s - forms d v s).finrank_range_add_finrank_ker
  rw [he] at hb
  have hl := common_bound h hs hd hn hg
  unfold common at hl
  omega

theorem difference_136 (hg : 136 ≤ gapGenus k M) :
    136 ≤ 2 * finrank k (LinearMap.range (forms d u s - forms d v s)) := by
  have hh := difference_bound h hs hd hn (by omega)
  omega

end Septic.Monodromy
