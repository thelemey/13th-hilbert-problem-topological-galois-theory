import Septic.SurfaceCubics

/-! Записка 23, §§7–8. Разбиения семи меток для системы 14b.
Если три пары лежат на прямой, а четвёртая не лежит, оставшиеся
три обязаны лежать на одной прямой. -/
namespace Septic.SurfaceCubics
variable {P L : Type} {onLine : P → L → Prop}

def UniqueLine (onLine : P → L → Prop) : Prop :=
  ∀ {i j l m}, i ≠ j → onLine i l → onLine j l → onLine i m → onLine j m → l = m

def Complement (onLine : P → L → Prop) : Prop :=
  ∀ {a b c d e f g l}, [a,b,c,d,e,f,g].Nodup →
    onLine a l → onLine b l → onLine c l → ¬ onLine d l →
      ∃ m, onLine e m ∧ onLine f m ∧ onLine g m

variable (hu : UniqueLine onLine) (ht : Complement onLine)
include hu ht

/-- Из четырёх коллинеарных пар и одной внешней следует, что прямая
через две оставшиеся пары содержит две исходные точки. -/
theorem four_force {a b c d e f g : P} {l : L}
    (h : [a,b,c,d,e,f,g].Nodup)
    (hd : onLine d l) (he : onLine e l) (hf : onLine f l) (hg : onLine g l)
    (ha : ¬ onLine a l) : onLine b l ∧ onLine c l := by
  simp at h
  have h₁ : [e,f,g,a,b,c,d].Nodup := by simp; grind
  have h₂ : [d,f,g,a,b,c,e].Nodup := by simp; grind
  obtain ⟨m,hb,hc,hd'⟩ := ht h₁ he hf hg ha
  obtain ⟨n,hb',hc',he'⟩ := ht h₂ hd hf hg ha
  have hmn := hu (show b ≠ c by grind) hb hc hb' hc'
  subst n
  have hml := hu (show d ≠ e by grind) hd' he' hd he
  subst m
  exact ⟨hb,hc⟩

/-- При наличии коллинеарной тройки вне её прямой не может быть
даже двух точек. Метки d,e произвольны среди четырёх оставшихся. -/
theorem at_most_one {a b c d e f g : P} {l : L}
    (h : [a,b,c,d,e,f,g].Nodup)
    (ha : onLine a l) (hb : onLine b l) (hc : onLine c l)
    (hd : ¬ onLine d l) : onLine e l := by
  apply Classical.byContradiction
  intro he
  obtain ⟨m,he',hf,hg⟩ := ht h ha hb hc hd
  have hh : [a,b,c,e,d,f,g].Nodup := by simp at h ⊢; grind
  obtain ⟨n,hd',hf',hg'⟩ := ht hh ha hb hc he
  have hmn := hu (show f ≠ g by simp at h; grind) hf hg hf' hg'
  subst n
  by_cases ham : onLine a m
  · have hnot : ¬ onLine b m := by
      intro hbm
      have hml := hu (show a ≠ b by simp at h; grind) ham hbm ha hb
      exact hd (hml ▸ hd')
    have hp : [b,a,c,d,e,f,g].Nodup := by simp at h ⊢; grind
    have hcm := (four_force hu ht hp hd' he' hf hg hnot).2
    have hml := hu (show a ≠ c by simp at h; grind) ham hcm ha hc
    exact hd (hml ▸ hd')
  obtain ⟨hbm,hcm⟩ := four_force hu ht h hd' he' hf hg ham
  have hml := hu (show b ≠ c by simp at h; grind) hbm hcm hb hc
  exact hd (hml ▸ hd')

omit hu ht in
theorem moment_obstruction {F : Type} [Lean.Grind.Field F] (r h : F)
    (hn : h ≠ 0) (h2 : (2 : F) ≠ 0) (hp : (-49*28 : F)*r^3 ≠ 0)
    (hv : variance r h = 0) (ht' : third r h = 0) : False := by
  unfold variance at hv
  have he : 2*h*(3*h+7*r) = 0 := by
    calc
      _ = 7*(2*r*h+h^2)-h^2 := by grind
      _ = 0 := hv
  have hh : (2:F)*h ≠ 0 := fun h0 => hn ((Lean.Grind.Field.of_mul_eq_zero h0).resolve_left h2)
  have he' := (Lean.Grind.Field.of_mul_eq_zero he).resolve_left hh
  have h3 := (six_equal r h (by grind)).2
  exact hp (by rw [← h3,ht']; grind)

end Septic.SurfaceCubics
