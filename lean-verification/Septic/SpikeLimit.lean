import Septic.MovingPlace

/-! Записка 44, §4. На метке 0 дробь сокращается до v, а на остальных
шести метках её добавка уходит в нуль. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] {p e : M} {x t : Label → M}
    {V : ValuationSubring M} {u : Label → Resid V} {v : Resid V}

def spike (t : Label → M) (p e : M) (i : Label) : M :=
  t i + e*(p-t 0)/(t i-t 0+e)

def sixLabels := univ.erase (0 : Label)

theorem spike_injective (hu : MovingLimit t p) :
    Function.Injective (repeated sixLabels t p) := by
  intro i j hh
  by_cases hi : i ∈ sixLabels <;> by_cases hj : j ∈ sixLabels <;>
    simp only [repeated,if_pos,hi,hj] at hh
  · exact hu.1 hh
  · exact (hu.2.1 i hh).elim
  · exact (hu.2.1 j hh.symm).elim
  · simp [sixLabels] at hi hj
    exact hi.trans hj.symm

theorem spike_limit (he : e ≠ 0) (ht : ∀ i, Reduces V (t i) (u i))
    (hp : Reduces V p v) (hz : Reduces V e 0) (hu : MovingLimit u v) (i : Label) :
    Reduces V (spike t p e i) (repeated sixLabels u v i) := by
  by_cases hi : i = 0
  · subst i
    simpa [spike,repeated,sixLabels,mul_div_cancel_left₀ _ he] using
      (show Reduces V (t 0+(p-t 0)) v by rwa [add_sub_cancel])
  · have hn : u i-u 0+0 ≠ 0 := by rw [add_zero]; exact sub_ne_zero.mpr (hu.1.ne hi)
    have h := (ht i).add ((hz.mul (hp.sub (ht 0))).div (((ht i).sub (ht 0)).add hz) hn)
    simpa [spike,repeated,sixLabels,hi] using h

theorem spike_excluded [CharZero F] [Algebra F M] {a : Label → F} (ha : Function.Injective a)
    (hp : Transcendental F p) (he : Transcendental F⟮p⟯ e)
    (hx : Hamilton x) (hn : ∃ i, x i ≠ 0) :
    ¬ ProjectivePair (spike (algebraMap F M ∘ a) p e) x := by
  intro h
  obtain ⟨V,u,v,hc,ht,hp',he',hu⟩ := moving_place ha hp he
  letI := hc
  have he₀ : e ≠ 0 := fun h' => he (h'.symm ▸ isAlgebraic_zero)
  exact hu.2.2 sixLabels (by decide) (by decide)
    (reduce_injective hx hn h (spike_limit he₀ ht hp' he' hu) (spike_injective hu))

end Septic
