/-! Записка 48, §5. Модель F₂⁷ в битовых координатах.
Для простоты достаточно устойчивости относительно двух явно заданных
чётных перестановок, семёрки и тройки. -/
namespace Septic.SignBinary

inductive Word where
  | bits (a b c d e f g : Bool)
  deriving DecidableEq
open Word

def constant (b : Bool) := bits b b b b b b b
def zero := constant false
def one := constant true

def add : Word → Word → Word
  | bits a b c d e f g, bits i j k l m n o =>
      bits (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) (e ^^ m) (f ^^ n) (g ^^ o)

def weightModTwo : Word → Bool
  | bits a b c d e f g => a ^^ b ^^ c ^^ d ^^ e ^^ f ^^ g

def even (w : Word) := weightModTwo w = false
def project (w : Word) := add w (constant (weightModTwo w))

def rot : Word → Word
  | bits a b c d e f g => bits g a b c d e f

def turn : Word → Word
  | bits a b c d e f g => bits b c a d e f g

theorem transversal (w : Word) :
    even (project w) ∧ (even w → project w = w) ∧
    (project w = zero ↔ w = zero ∨ w = one) ∧
    project (rot w) = rot (project w) ∧ project (turn w) = turn (project w) := by
  cases w with
  | bits a b c d e f g =>
    unfold even
    revert a b c d e f g
    decide +kernel

theorem linear (v w : Word) : project (add v w) = add (project v) (project w) := by
  have pair : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    decide +kernel
  have hp : weightModTwo (add v w) = (weightModTwo v ^^ weightModTwo w) := by
    cases v with
    | bits a b c d e f g =>
      cases w with
      | bits i j k l m n o =>
        simp only [add,weightModTwo]
        rw [pair (a) (i) b j,
            pair (a ^^ b) (i ^^ j) c k,
            pair (a ^^ b ^^ c) (i ^^ j ^^ k) d l,
            pair (a ^^ b ^^ c ^^ d) (i ^^ j ^^ k ^^ l) e m,
            pair (a ^^ b ^^ c ^^ d ^^ e) (i ^^ j ^^ k ^^ l ^^ m) f n,
            pair (a ^^ b ^^ c ^^ d ^^ e ^^ f) (i ^^ j ^^ k ^^ l ^^ m ^^ n) g o]
  unfold project
  rw [hp]
  generalize weightModTwo v = i
  generalize weightModTwo w = j
  cases v; cases w
  simp only [constant,add]
  congr 1 <;> apply pair

theorem fibers (v w : Word) :
    project v = project w ↔ v = w ∨ v = add w one := by
  have h (x y : Word) : add x y = zero ↔ x = y := by
    cases x; cases y
    simp [add,zero,constant]
  have h' : add v w = one ↔ v = add w one := by
    cases v; cases w
    have swap : ∀ a b : Bool, (¬ a = b) ↔ a = !b := by decide +kernel
    simp [add,one,constant,swap]
  rw [← h,← linear,(transversal _).2.2.1,h,h']

def edge := bits true true false false false false false

def adjacent : Word → Prop
  | bits a b _ _ _ _ _ => a = b

instance (w : Word) : Decidable (adjacent w) := by cases w; unfold adjacent; infer_instance

theorem get_edge (w : Word) : adjacent w ∨ add w (turn w) = edge ∨
    turn (turn (add w (turn w))) = edge := by
  cases w with
  | bits a b c d e f g =>
    revert a b c d e f g
    decide +kernel

theorem cyclic (w : Word) (he : even w)
    (h0 : adjacent w) (h1 : adjacent (rot w)) (h2 : adjacent (rot (rot w)))
    (h3 : adjacent (rot (rot (rot w)))) (h4 : adjacent (rot (rot (rot (rot w)))))
    (h5 : adjacent (rot (rot (rot (rot (rot w)))))) : w = zero := by
  cases w with
  | bits a b c d e f g =>
    revert a b c d e f g
    unfold even
    decide +kernel

def chooseEdge (b : Bool) (x : Word) := if b then x else zero

/-- Коэффициенты шести соседних пар — частичные суммы координат. -/
def path : Word → Word
  | bits a b c d e f _ =>
    let p := a ^^ b
    let q := p ^^ c
    let r := q ^^ d
    let s := r ^^ e
    add (chooseEdge a edge)
     (add (chooseEdge p (rot edge))
      (add (chooseEdge q (rot (rot edge)))
       (add (chooseEdge r (rot (rot (rot edge))))
        (add (chooseEdge s (rot (rot (rot (rot edge)))))
          (chooseEdge (s ^^ f) (rot (rot (rot (rot (rot edge))))))))))

theorem path_eq (w : Word) (he : even w) : path w = w := by
  cases w with
  | bits a b c d e f g =>
    revert a b c d e f g
    unfold even
    decide +kernel

/-- Любое линейное подпространство чётного веса, устойчивое относительно
rot и turn, либо нулевое, либо совпадает со всем пространством чётного веса. -/
theorem simple (W : Word → Prop) (hz : W zero)
    (ha : ∀ {x y}, W x → W y → W (add x y))
    (hr : ∀ {x}, W x → W (rot x)) (ht : ∀ {x}, W x → W (turn x))
    (he : ∀ x, W x → even x) :
    (∀ x, W x ↔ x = zero) ∨ (∀ x, W x ↔ even x) := by
  by_cases hu : W edge
  · right
    have hc (b : Bool) {x : Word} (h : W x) : W (chooseEdge b x) := by
      cases b
      · exact hz
      exact h
    intro x
    refine ⟨he x,fun hx => ?_⟩
    rw [← path_eq x hx]
    cases x
    exact ha (hc _ hu) (ha (hc _ (hr hu)) (ha (hc _ (hr (hr hu)))
      (ha (hc _ (hr (hr (hr hu)))) (ha (hc _ (hr (hr (hr (hr hu)))))
        (hc _ (hr (hr (hr (hr (hr hu))))))))))
  left
  have adj {x} (hx : W x) : adjacent x := by
    have hs := ha hx (ht hx)
    rcases get_edge x with h|h|h
    · exact h
    · exact False.elim (hu (h ▸ hs))
    exact False.elim (hu (h ▸ ht (ht hs)))
  intro x
  refine ⟨fun hx => ?_,fun h => h.symm ▸ hz⟩
  exact cyclic x (he x hx) (adj hx) (adj (hr hx)) (adj (hr (hr hx)))
    (adj (hr (hr (hr hx)))) (adj (hr (hr (hr (hr hx)))))
    (adj (hr (hr (hr (hr (hr hx))))))

end Septic.SignBinary
