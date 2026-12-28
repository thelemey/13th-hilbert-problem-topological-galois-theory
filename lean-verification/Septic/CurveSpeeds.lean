import Septic.SpeedGeneric
import Septic.DerivativeDifference

/-! Записка 48. Дифференцирование с d u = 1 оставляет поле
кривой устойчивым. Проверку одного определителя можно перенести
на каждую пару критических точек, независимую над этим полем. -/
namespace Septic
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {D : IntermediateField k M} {d : Derivation k M M} {u p q : M} {t : Label → M}

theorem curve_derivative_mem (ht : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (hn : Transcendental k u) (hd : d u = 1)
    {x : M} (hx : x ∈ D) : d x ∈ D := by
  let a : D := ⟨u,hu⟩
  have ha : Transcendental k a := fun h => hn (h.algHom D.val)
  have hb : IsTranscendenceBasis k ![a] :=
    (algebraicIndependent_iff_transcendental.mpr ha).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [ht])
  obtain ⟨δ,hδ⟩ := coordinates_of_independent hb.1
  have hh (i : Fin 1) :
      d (algebraMap D M (![a] i)) - algebraMap D M (δ 0 (![a] i)) ∈ (⊥ : Submodule D M) := by
    rw [hδ,if_pos (Subsingleton.elim i 0),map_one]
    rw [Subsingleton.elim i (0 : Fin 1)]
    change d u - 1 ∈ (⊥ : Submodule D M)
    rw [hd,sub_self]; exact Submodule.zero_mem _
  have he := derivative_difference hb (δ 0) d ⊥ hh (⟨x,hx⟩ : D)
  rw [Submodule.mem_bot,sub_eq_zero] at he
  exact he.symm ▸ (δ 0 (⟨x,hx⟩ : D)).property

theorem curve_speed_generic (ht : Algebra.trdeg k D = 1)
    (hu : u ∈ D) (hn : Transcendental k u) (hd : d u = 1) (hm : ∀ i, t i ∈ D)
    (h : speedDet t (d ∘ t) 0 1 ≠ 0) (hi : AlgebraicIndependent D ![q,p]) :
    (speedBlock t (d ∘ t) p q).det ≠ 0 := by
  let f (i) : D := ⟨t i,hm i⟩
  let g (i) : D := ⟨d (t i),curve_derivative_mem ht hu hn hd (hm i)⟩
  exact speed_independent_of_lift (t := t) (b := d ∘ t) (p := p) (q := q)
    (F := D) f g hi rfl rfl h

end Septic
