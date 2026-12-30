/-! Записка 07, §§3–4. Явные последовательности характеров при
понижении размерности. После первого раздутия сохраняем нормальную
прямую, а при каждом следующем сечении удаляем первый вес.
Оба НОД относятся ко всем орбитам поверхности, не только к отмеченным.
Для индекса скручивания отдельно используется делимость степеней. -/

namespace Septic.BlowupOrbits

def cut {A : Type} [Sub A] : List A → List A
  | [] => []
  | a :: xs => xs.map (fun x => x-a)

def after {A : Type} [Sub A] (xs : List A) : Nat → List A
  | 0 => xs
  | n+1 => cut (after xs n)

def tangent5 : List (Fin 5) :=
  cut [1,2,3,4,0,0,0] ++ [1]

def tangent7 : List (Fin 7) :=
  cut [1,2,3,4,5,6,0] ++ [1]

theorem cyclic_steps :
    (∀ n : Fin 6, ∀ i : Fin 5,
      (after tangent5 n.val).all (fun a => a*i == 0) = true → i = 0) ∧
    (∀ n : Fin 6, ∀ i : Fin 7,
      (after tangent7 n.val).all (fun a => a*i == 0) = true → i = 0) ∧
    after tangent5 5 = [0,2] ∧ after tangent7 5 = [1,3] := by
  decide +kernel

abbrev W := Fin 3 × Fin 3

local instance : Sub W := ⟨fun a b => (a.1-b.1,a.2-b.2)⟩

def tangent9 : List W :=
  let raw : List W := [(1,0),(0,0),(0,0),(2,0),(0,2),(0,0),(0,1)]
  cut raw ++ [(1,0)]

def value (w g : W) := w.1*g.1 + w.2*g.2

theorem plane_steps :
    (∀ n : Fin 6, ∀ i j : Fin 3,
      (after tangent9 n.val).all (fun w => value w (i,j) == 0) = true → i = 0 ∧ j = 0) ∧
    after tangent9 5 = [(0,1),(2,0)] := by
  decide +kernel

/-- Все возможные длины орбит при исчезновении силовских двоек
из стабилизаторов делятся на два. -/
theorem parity (n h : Nat) (he : n*h = 2520) (hn : ¬ 8 ∣ h) : 2 ∣ n := by
  have ha : n % 8 * (h % 8) % 8 = 0 := by
    rw [← Nat.mul_mod, he]
  have hb : ∀ a b : Fin 8, (a.val*b.val)%8 = 0 → b.val ≠ 0 → a.val%2 = 0 := by
    decide
  have hh := hb ⟨_,Nat.mod_lt n (by decide : 0 < 8)⟩
    ⟨_,Nat.mod_lt h (by decide : 0 < 8)⟩ ha (fun e => hn (Nat.dvd_of_mod_eq_zero e))
  change n%8%2 = 0 at hh
  omega

def Common {X : Type} (d : X → Nat) (n : Nat) : Prop := ∀ x, n ∣ d x

def IsIndex {X : Type} (d : X → Nat) (n : Nat) : Prop :=
  Common d n ∧ ∀ m, Common d m → m ∣ n

theorem marked :
    315*8 = 2520 ∧ 280*9 = 2520 ∧ 504*5 = 2520 ∧ 360*7 = 2520 ∧
    630*4 = 2520 ∧ 630 = 315*2 := by decide

theorem four {X : Type} (d : X → Nat) (n m : Nat) (h : Common d n)
    (a b c e : X) (ha : d a = m) (hb : d b = 280) (hc : d c = 504) (he : d e = 360)
    (hg : Nat.gcd (Nat.gcd m 280) (Nat.gcd 504 360) = n) : IsIndex d n := by
  refine ⟨h,fun r hr => ?_⟩
  rw [← hg,← ha,← hb,← hc,← he]
  exact Nat.dvd_gcd (Nat.dvd_gcd (hr a) (hr b)) (Nat.dvd_gcd (hr c) (hr e))

theorem downstairs {X : Type} (d : X → Nat)
    (a b c e : X) (ha : d a = 315) (hb : d b = 280) (hc : d c = 504) (he : d e = 360) :
    IsIndex d 1 :=
  four d 1 315 (fun _ => Nat.one_dvd _) a b c e ha hb hc he (by decide)

theorem upstairs {X : Type} (d : X → Nat)
    (stabilizer : ∀ x, ∃ h, d x*h = 2520 ∧ ¬ 8 ∣ h)
    (a b c e : X) (ha : d a = 630) (hb : d b = 280) (hc : d c = 504) (he : d e = 360) :
    IsIndex d 2 := by
  refine four d 2 630 ?_ a b c e ha hb hc he (by decide)
  intro x
  obtain ⟨h,he',hn⟩ := stabilizer x
  exact parity _ _ he' hn

theorem index_unchanged {X Y : Type} (d : X → Nat) (f : Y → Nat)
    (push : ∀ y, ∃ x, d x ∣ f y) (lift : ∀ x, ∃ y, f y = d x)
    {n : Nat} (h : IsIndex d n) : IsIndex f n := by
  constructor
  · intro y
    obtain ⟨x,hx⟩ := push y
    exact Nat.dvd_trans (h.1 x) hx
  · intro m hm
    apply h.2
    intro x
    obtain ⟨y,hy⟩ := lift x
    exact hy ▸ hm y

end Septic.BlowupOrbits
