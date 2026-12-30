/-! Записка 05, §§2–5. Коэффициенты в орбитах централизатора,
два дифференциала и переход от соответствий на B к индексу. -/
namespace Septic.IndexCycles

/-- 24 — порядок централизатора. Число орбит A равно половине
длины орбиты централизатора. Стабилизатор имеет порядок 2s, s нечётно. -/
theorem orbit_even {n s : Nat} (h : 2*n*(2*s) = 24) (hs : s%2 = 1) :
    n%2 = 0 := by
  have he : 4*(n*s) = 24 := by
    calc
      _ = 2*n*(2*s) := by
        rw [show 4 = 2*2 from rfl]
        ac_rfl
      _ = _ := h
  have hn : n*s = 6 := by omega
  have hm := congrArg (fun x : Nat => x%2) hn
  change n*s%2 = 0 at hm
  rw [Nat.mul_mod,hs,Nat.mul_one,Nat.mod_mod] at hm
  exact hm

def count : List Int → Int
  | [] => 0
  | x :: xs => x + count xs

theorem uniform (l : List Int) (a : Int) (h : ∀ x ∈ l, x%2 = a%2) :
    count l % 2 = ((l.length : Int)*a)%2 := by
  induction l with
  | nil => simp [count]
  | cons x l ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [count,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

def central (l : List Int) : Prop :=
  (∃ s, 2*l.length*(2*s) = 24 ∧ s%2 = 1) ∧ ∃ a : Int, ∀ x ∈ l, x%2 = a%2

theorem block {l : List Int} (h : central l) : count l % 2 = 0 := by
  obtain ⟨⟨s,hs,hs'⟩,a,ha⟩ := h
  have he : (l.length : Int)%2 = 0 := by have := orbit_even hs hs'; omega
  rw [uniform l a ha,Int.mul_emod,he,Int.zero_mul]; rfl

def total : List (List Int) → Int
  | [] => 0
  | l :: ls => count l + total ls

/-- Допускаются отрицательные кратности циклов. -/
theorem degree_four {ls : List (List Int)} (hs : ∀ l ∈ ls, central l)
    (free : Int) : 4 ∣ 2*total ls + 4*free := by
  have he : total ls % 2 = 0 := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have hh := block (hs l (by simp))
      have ht := ih (fun y hy => hs y (by simp [hy]))
      rw [total]
      omega
  omega

/-- На E₃ умножение на класс точки u инъективно на строке нуль.
Из правила Лейбница и d₃(u)=0 получаем d₃(a)=0 для строки два. -/
theorem third {A B C : Type} [Zero A] [Zero B] [Zero C]
    (point : A → B) (inj : ∀ x, point x = 0 → x = 0)
    (d : C → A) (leibniz : ∀ a, point (d a) = 0) : ∀ a, d a = 0 :=
  fun a => inj _ (leibniz a)

/-- На E₅ в нечётной характеристике d₅(u²)=2u d₅(u). -/
theorem fifth {A B : Type} [Zero A] [Zero B] [Add B]
    (point : A → B) (inj : ∀ x, point x = 0 → x = 0)
    (odd : ∀ x : B, x+x = 0 → x = 0)
    (du : A) (leibniz : point du + point du = 0) : du = 0 :=
  inj _ (odd _ leibniz)

theorem index_twelve {i b m : Nat} (hi : 0 < i)
    (h₄ : 4 ∣ m) (h₃ : 3 ∣ m) (hm : m ∣ 7*i)
    (h : i ∣ b) (h₂ : b ∣ 1260) (h₃' : b ∣ 840)
    (h₅ : b ∣ 504) (h₇ : b ∣ 360) : i = 12 ∧ b = 12 := by
  have hl : 12 ∣ i := by
    have := Nat.dvd_trans h₄ hm
    have := Nat.dvd_trans h₃ hm
    omega
  have hb : b ∣ 12 := by
    have h₁ := Nat.dvd_sub h₂ h₃'
    have h₂' := Nat.dvd_sub h₅ h₁
    have h₃'' := Nat.dvd_sub h₇ (Nat.dvd_mul_right_of_dvd h₂' 4)
    have h₄' := Nat.dvd_sub h₂' (Nat.dvd_mul_right_of_dvd h₃'' 3)
    exact h₄'
  have hu := Nat.le_of_dvd (by decide : 0 < 12) hb
  have hp := Nat.le_of_dvd (by decide : 0 < 12) (Nat.dvd_trans h hb)
  have he := Nat.le_of_dvd hi hl
  have hm := Nat.le_of_dvd (show 0 < b by
    have hh := Nat.le_of_dvd (by decide : 0 < 12) hb
    apply Classical.byContradiction
    intro hn
    have hh' : b = 0 := by omega
    rw [hh'] at hb
    exact (by decide : ¬ (0 : Nat) ∣ 12) hb) h
  omega

end Septic.IndexCycles
