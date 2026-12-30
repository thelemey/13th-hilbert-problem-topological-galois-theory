/-! Записка 06, §§4–5. Разбиение пяти точек для разделения
кубиками, неравенства Кнезера и исключение возможных степеней
общего дивизора. Геометрические предпосылки сформулированы явно. -/
namespace Septic.Minimum

variable {α β : Type} (f : α → β)

/-- Направления из выделенной шестой точки. Никакие четыре из пяти
точек не имеют одного направления. -/
def Directions (l : List α) : Prop :=
  ∀ a b c d e, l.Perm [a,b,c,d,e] → ¬ (f a = f b ∧ f a = f c ∧ f a = f d)

def Split (l : List α) : Prop :=
  ∃ a b c d e, l.Perm [a,b,c,d,e] ∧ f a ≠ f b ∧ f c ≠ f d

theorem after_pair {l : List α} (h : Directions f l)
    {a b c d e : α} (hp : l.Perm [a,b,c,d,e]) (hab : f a ≠ f b) : Split f l := by
  by_cases hcd : f c = f d
  · by_cases hce : f c = f e
    · have h₁ : [a,b,c,d,e].Perm [c,d,e,a,b] :=
        List.perm_append_comm (l₁ := [a,b]) (l₂ := [c,d,e])
      have h₂ : [c,d,e,a,b].Perm [c,d,e,b,a] :=
        List.Perm.cons c (.cons d (.cons e (.swap b a [])))
      have hac : f a ≠ f c := fun he => h c d e a b (hp.trans h₁) ⟨hcd,hce,he.symm⟩
      have hbd : f b ≠ f d := fun he =>
        h c d e b a ((hp.trans h₁).trans h₂) ⟨hcd,hce,hcd.trans he.symm⟩
      exact ⟨a,c,b,d,e,hp.trans (.cons a (.swap c b [d,e])),hac,hbd⟩
    · exact ⟨a,b,c,e,d,hp.trans (.cons a (.cons b (.cons c (.swap e d [])))),hab,hce⟩
  · exact ⟨a,b,c,d,e,hp,hab,hcd⟩

theorem split_five (a b c d e : α) (h : Directions f [a,b,c,d,e]) :
    Split f [a,b,c,d,e] := by
  by_cases hab : f a = f b
  · by_cases hac : f a = f c
    · have had : f a ≠ f d := fun he => h a b c d e (.refl _) ⟨hab,hac,he⟩
      exact after_pair f h (.cons a (List.perm_middle (a := d) (l₁ := [b,c]) (l₂ := [e]))) had
    · exact after_pair f h (.cons a (.swap c b [d,e])) hac
  · exact after_pair f h (.refl _) hab

/-- Две независимые зависимости и тривиальность полей стабилизаторов. -/
theorem dimensions (u v w : Nat) (hv : 2*u ≤ v+1)
    (hw : v+u ≤ w+1) (ht : w ≤ 10) :
    u ≤ 4 ∧ (u = 4 → v = 7 ∧ w = 10 ∧ 10-v = 3) := by
  omega

theorem sole_relation : 2*4 ≤ 8+1 ∧ 8+4 ≤ 11+1 ∧ 10-8 = 2 := by decide

/-- Двенадцать точек не могут быть изолированным пересечением трёх
квадрик. Чётная степень общей части строго меньше четырёх. -/
theorem divisor_degree (d : Nat) (he : 2 ∣ d) (hd : d < 4)
    (hb : d = 0 → 12 ≤ 2*2*2) : d = 2 := by omega

theorem orbit_bound (m : Nat) (hm : m ≤ 2) (h : 12 ≤ 4*m) : False := by omega

theorem obstruction (d : Nat) (h : d = 12 ∨ d = 24)
    (i : Nat) (hd : i ∣ d)
    (hi : i = 1 ∨ 7 ∣ i ∨ 15 ∣ i ∨ 21 ∣ i ∨ 35 ∣ i) : i = 1 := by
  rcases hi with h1|h7|h15|h21|h35
  · exact h1
  · have := Nat.dvd_trans h7 hd
    omega
  · have := Nat.dvd_trans h15 hd
    omega
  · have := Nat.dvd_trans h21 hd
    omega
  · have := Nat.dvd_trans h35 hd
    omega

end Septic.Minimum
