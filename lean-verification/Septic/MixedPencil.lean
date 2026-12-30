/-! Записка 17. Ранг разности сопряжённых систем (§3)
и число допустимых значений характера на прямой (§4). -/
namespace Septic.MixedPencil
open Lean.Grind
variable {K I J H : Type} [Field K]

def same (v w : I → K) := ∀ i j, v i * w j - v j * w i = 0

theorem flip {u v : I → K} (h : same u v) : same v u := by
  intro i j
  have := h i j
  grind

theorem chain {u v w : I → K} (hn : ∃ t, v t ≠ 0)
    (hu : same u v) (hw : same v w) : same u w := by
  obtain ⟨t,ht⟩ := hn
  intro i j
  have hi := hu i t
  have hj := hu j t
  have hi' := hw t i
  have hj' := hw t j
  have he : v t * (u i * w j - u j * w i) = 0 := by grind
  exact (Field.of_mul_eq_zero he).resolve_left ht

theorem common {p : H → I → K} {q : H → J → K}
    (hp : ∀ h, ∃ i, p h i ≠ 0) (hq : ∀ h, ∃ j, q h j ≠ 0)
    (he : ∀ h l, same (p h) (p l) ∨ same (q h) (q l)) :
    (∀ h l, same (p h) (p l)) ∨ (∀ h l, same (q h) (q l)) := by
  by_cases ha : ∀ h l, same (p h) (p l)
  · exact Or.inl ha
  right
  have hn : ∃ a b, ¬ same (p a) (p b) := by
    apply Classical.byContradiction
    intro h
    exact ha (fun a b => Classical.byContradiction (fun h' => h ⟨a,b,h'⟩))
  obtain ⟨a,b,hab⟩ := hn
  have hq' := (he a b).resolve_left hab
  have along (c : H) : same (q a) (q c) := by
    rcases he a c with h|h
    · rcases he b c with h'|h'
      · exact False.elim (hab (chain (hp c) h (flip h')))
      · exact chain (hq b) hq' h'
    · exact h
  exact fun h l => chain (hq a) (flip (along h)) (along l)

def minor (A : I → J → K) (i j : I) (r s : J) :=
  A i r*A j s - A i s*A j r

def delta (p : H → I → K) (q : H → J → K) (h l : H) (i : I) (r : J) :=
  p h i*q h r - p l i*q l r

theorem factor (p : H → I → K) (q : H → J → K) (h l : H) (i j : I) (r s : J) :
    minor (delta p q h l) i j r s =
      (p h i * p l j - p h j * p l i) * (q h s * q l r - q h r * q l s) := by
  unfold minor delta
  grind

/-- При отсутствии общей прямой в обоих множителях получаем
конкретный ненулевой минор разности двух систем ранга один. -/
theorem rank_two {p : H → I → K} {q : H → J → K}
    (hp : ∀ h, ∃ i, p h i ≠ 0) (hq : ∀ h, ∃ j, q h j ≠ 0)
    (np : ¬ ∀ h l, same (p h) (p l)) (nq : ¬ ∀ h l, same (q h) (q l)) :
    ∃ h l i j r s, minor (delta p q h l) i j r s ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply (common hp hq ?_).elim np nq
  intro h l
  by_cases e : same (p h) (p l)
  · exact Or.inl e
  right
  intro r s
  apply Classical.byContradiction
  intro hq'
  apply e
  intro i j
  have hz : minor (delta p q h l) i j s r = 0 :=
    Classical.byContradiction (fun hm => hn ⟨h,l,i,j,s,r,hm⟩)
  rw [factor] at hz
  exact (Field.of_mul_eq_zero hz).resolve_right hq'

def pencil (A B : I → J → K) (t : K) (i : I) (r : J) := A i r + t * B i r

/-- Если минор старшего коэффициента ненулевой и уже известны
два разных нуля минора пучка, то других значений быть не может. -/
theorem at_most_two (A B : I → J → K) (i j : I) (r s : J)
    (hb : minor B i j r s ≠ 0) {a b t : K} (hd : a ≠ b)
    (ha : minor (pencil A B a) i j r s = 0)
    (hb' : minor (pencil A B b) i j r s = 0)
    (ht : minor (pencil A B t) i j r s = 0) : t = a ∨ t = b := by
  have hz : minor B i j r s * ((a-b)*((t-a)*(t-b))) = 0 := by
    unfold minor pencil at ha hb' ht
    unfold minor
    grind
  have hne : a-b ≠ 0 := by intro h; grind
  have h := (Field.of_mul_eq_zero ((Field.of_mul_eq_zero hz).resolve_left hb)).resolve_left hne
  rcases Field.of_mul_eq_zero h with h|h
  · left; grind
  · right; grind

end Septic.MixedPencil
