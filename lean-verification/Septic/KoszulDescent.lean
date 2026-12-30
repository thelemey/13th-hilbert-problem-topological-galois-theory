/-! Записка 12, §§3 и 5. Точные последовательности когомологий.
В первой части B, A — два левых члена комплекса Кошуля, I — идеал Z.
Все рассуждения о точности проводятся для аддитивных групп. -/
namespace Septic.KoszulDescent
open Lean.Grind

def ExactAt {A B C : Type} [Zero C] (f : A → B) (g : B → C) : Prop :=
  ∀ b, g b = 0 ↔ ∃ a, f a = b

def Vanishes (A : Type) [Zero A] : Prop := ∀ a : A, a = 0

def Bij {A B : Type} (f : A → B) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b)

theorem middle {B I A : Type} [Zero B] [Zero I] [Zero A]
    {f : B → I} {g : I → A} (hf : f 0 = 0) (he : ExactAt f g)
    (hb : Vanishes B) (ha : Vanishes A) : Vanishes I := by
  intro i
  obtain ⟨b,rfl⟩ := (he i).mp (ha _)
  rw [hb b,hf]

/-- Одно уравнение. Применяется также ко второй короткой
последовательности в случае двух уравнений. -/
theorem restriction {I P Z J : Type} [Zero I] [IntModule P] [IntModule Z] [Zero J]
    {l : I → P} {r : P → Z} {d : Z → J}
    (hl : l 0 = 0) (hr : ∀ a b, r (a-b) = r a - r b)
    (he : ExactAt l r) (hd : ExactAt r d) (hi : Vanishes I) (hj : Vanishes J) :
    Bij r := by
  constructor
  · intro a b h
    have hz : r (a-b) = 0 := by rw [hr,h]; grind
    obtain ⟨x,hx⟩ := (he _).mp hz
    rw [hi x,hl] at hx
    grind
  · exact fun z => (hd z).mp (hj _)

/-- Для i ≤ 2 используются Hⁱ(B), Hⁱ⁺¹(B), Hⁱ⁺¹(A), Hⁱ⁺²(A).
Таким образом для B достаточно исчезновения до 3, для A до 4. -/
theorem two_equations {B B' I I' A' A'' P Z : Type}
    [Zero B] [Zero B'] [Zero I] [Zero I'] [Zero A'] [Zero A'']
    [IntModule P] [IntModule Z]
    {f : B → I} {g : I → A'} {f' : B' → I'} {g' : I' → A''}
    {l : I → P} {r : P → Z} {d : Z → I'}
    (hf : f 0 = 0) (hf' : f' 0 = 0) (hl : l 0 = 0)
    (hr : ∀ a b, r (a-b) = r a - r b)
    (h : ExactAt f g) (h' : ExactAt f' g') (he : ExactAt l r) (hd : ExactAt r d)
    (hb : Vanishes B) (hb' : Vanishes B') (ha' : Vanishes A') (ha'' : Vanishes A'') :
    Bij r :=
  restriction hl hr he hd (middle hf h hb ha') (middle hf' h' hb' ha'')

/-- В квадрате модификации X — когомологии разрешения,
B — центра, D — полного прообраза, C — сумма по компонентам.
OX, OZ, OP — когомологии структурных пучков. -/
theorem descend {Z X B D C OX OZ OP : Type}
    [Zero X] [Zero B] [IntModule D] [Zero C]
    (toX : Z → X) (toB : Z → B) (res : X → D) (inc : B → D) (parts : D → C)
    (lowX : X → Prop) (lowD : D → Prop)
    (pure : ∀ x, lowX x → x = 0)
    (strict : ∀ x, lowD (res x) → ∃ y, lowX y ∧ res y = res x)
    (weights : ∀ y, parts y = 0 → lowD y)
    (hr : res 0 = 0) (hi : inc 0 = 0)
    (he : ExactAt (fun z => (toX z,toB z)) (fun p => res p.1 - inc p.2))
    (cx : X → OX) (cz : Z → OZ) (pull : OZ → OX) (r : OP → OZ)
    (natural : ∀ z, pull (cz z) = cx (toX z)) (iso : Bij r)
    (η : X) (zero : parts (res η) = 0) : ∃ t, pull (r t) = cx η := by
  obtain ⟨y,hy,hy'⟩ := strict η (weights _ zero)
  rw [pure y hy,hr] at hy'
  have hz : res η - inc 0 = 0 := by rw [hi,← hy']; grind
  obtain ⟨z,hz'⟩ := (he (η,0)).mp hz
  have hx : toX z = η := congrArg Prod.fst hz'
  obtain ⟨t,ht⟩ := iso.2 (cz z)
  exact ⟨t,by rw [ht,natural,hx]⟩

/-- Удаляем инвариантную часть поднятого класса, если его
усреднение равно нулю и смешанная часть инвариантна. -/
theorem nontrivial {Y X : Type} [IntModule Y] [IntModule X]
    (pull : Y → X) (ay : Y → Y) (ax : X → X)
    (hp : ∀ a b, pull (a-b) = pull a - pull b)
    (ha : ∀ a b, ay (a-b) = ay a - ay b) (hi : ∀ y, ay (ay y) = ay y)
    (hc : ∀ y, ax (pull y) = pull (ay y)) (hs : ∀ a b, ax (a+b) = ax a + ax b)
    (x : X) (hn : ax x = 0) (h : ∃ y u, x = pull y + u ∧ ax u = u) :
    ∃ y, ay y = 0 ∧ pull y = x := by
  obtain ⟨y,u,hx,hu⟩ := h
  rw [hx,hs,hc,hu] at hn
  refine ⟨y - ay y,?_,?_⟩
  · rw [ha,hi]; grind
  · rw [hp,hx]; grind

end Septic.KoszulDescent
