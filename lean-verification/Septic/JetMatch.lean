import Septic.LiftTangent

/-! Записка 47. Сравнение элемента поля с численной струёй
посредством одного и того же кольца нормирования. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}

namespace RingMatch
variable {A B C D S : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing S]

def Rel (l : S →+* A) (r : S →+* B) (a : C →+* A) (b : D →+* B) (x : C) (y : D) : Prop :=
  ∃ w, l w = a x ∧ r w = b y

variable {l : S →+* A} {r : S →+* B} {a : C →+* A} {b : D →+* B}
    {x y : C} {X' Y' : D}

theorem add (h : Rel l r a b x X') (g : Rel l r a b y Y') :
    Rel l r a b (x+y) (X'+Y') := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := g
  exact ⟨u+v,by rw [map_add,hu,hv,map_add],by rw [map_add,hu',hv',map_add]⟩

theorem sub (h : Rel l r a b x X') (g : Rel l r a b y Y') :
    Rel l r a b (x-y) (X'-Y') := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := g
  exact ⟨u-v,by rw [map_sub,hu,hv,map_sub],by rw [map_sub,hu',hv',map_sub]⟩

theorem mul (h : Rel l r a b x X') (g : Rel l r a b y Y') :
    Rel l r a b (x*y) (X'*Y') := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := g
  exact ⟨u*v,by rw [map_mul,hu,hv,map_mul],by rw [map_mul,hu',hv',map_mul]⟩

theorem pow (h : Rel l r a b x X') (n : ℕ) :
    Rel l r a b (x^n) (X'^n) := by
  obtain ⟨u,hu,hu'⟩ := h
  exact ⟨u^n,by rw [map_pow,hu,map_pow],by rw [map_pow,hu',map_pow]⟩

end RingMatch

def JetMatch (V : ValuationSubring M) (j : F →+* Resid V)
    (d : Fin 3 → Derivation k M M) (x : M) (X' : Tangent F) : Prop :=
  RingMatch.Rel (jetMap V.subtype) (jetMap (IsLocalRing.residue V)) (recordJet d) (jetMap j) x X'

namespace JetMatch

theorem scalar (h : JetMatch V j d x X') : Reduces V x (j X'.fst) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w.fst,congrArg TrivSqZeroExt.fst hw,congrArg TrivSqZeroExt.fst he⟩

theorem direction (h : JetMatch V j d x X') (i : Fin 3) : Reduces V (d i x) (j (X'.snd i)) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w.snd i,congrFun (congrArg TrivSqZeroExt.snd hw) i,
    congrFun (congrArg TrivSqZeroExt.snd he) i⟩

theorem build (hx : Reduces V x (j X'.fst)) (hd : ∀ i, Reduces V (d i x) (j (X'.snd i))) :
    JetMatch V j d x X' := by
  obtain ⟨w,hw,he⟩ := hx
  choose v hv hu using hd
  exact ⟨(w,v),TrivSqZeroExt.ext hw (funext hv),TrivSqZeroExt.ext he (funext hu)⟩

theorem ne_zero (h : JetMatch V j d x X') (hn : X'.fst ≠ 0) : x ≠ 0 :=
  h.scalar.ne_zero ((map_ne_zero j).mpr hn)

theorem nat (n : ℕ) : JetMatch V j d n n :=
  ⟨n,(map_natCast _ _).trans (map_natCast _ _).symm,(map_natCast _ _).trans (map_natCast _ _).symm⟩

theorem add (h : JetMatch V j d x X') (g : JetMatch V j d y Y') :
    JetMatch V j d (x+y) (X'+Y') := RingMatch.add h g

theorem sub (h : JetMatch V j d x X') (g : JetMatch V j d y Y') :
    JetMatch V j d (x-y) (X'-Y') := RingMatch.sub h g

theorem mul (h : JetMatch V j d x X') (g : JetMatch V j d y Y') :
    JetMatch V j d (x*y) (X'*Y') := RingMatch.mul h g

theorem pow (h : JetMatch V j d x X') (n : ℕ) : JetMatch V j d (x^n) (X'^n) := RingMatch.pow h n

end JetMatch
end Septic.Diagram
