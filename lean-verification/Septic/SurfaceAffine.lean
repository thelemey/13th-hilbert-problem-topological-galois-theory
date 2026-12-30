import Septic.SurfacePairMatrix

/-! Записка 23, §8. Шесть пар на прямой и первые три нулевые
степенные суммы вынуждают принадлежность седьмой пары той же прямой. -/
namespace Septic.SurfaceCubics
open Lean.Grind
variable {P F : Type} [Field F]

def zeroPowers (a b c d e f g : F) :=
  a+b+c+d+e+f+g = 0 ∧
  a^2+b^2+c^2+d^2+e^2+f^2+g^2 = 0 ∧
  a^3+b^3+c^3+d^3+e^3+f^3+g^3 = 0

def Centered (x : P → F) := ∀ i j k l m n p,
  [i,j,k,l,m,n,p].Nodup → zeroPowers (x i) (x j) (x k) (x l) (x m) (x n) (x p)

theorem shift_moments (a b c d e f g m n h : F) (hx : zeroPowers a b c d e f g)
    (hy : zeroPowers (m*a+n) (m*b+n) (m*c+n) (m*d+n) (m*e+n) (m*f+n) (m*g+n+h)) :
    7*n+h = 0 ∧ variance (m*g) h = 0 ∧ third (m*g) h = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := hx
  obtain ⟨k₁,k₂,k₃⟩ := hy
  have H : 7*n+h = 0 := by
    calc
      _ = ((m*a+n)+(m*b+n)+(m*c+n)+(m*d+n)+(m*e+n)+(m*f+n)+(m*g+n+h)) -
          m*(a+b+c+d+e+f+g) := by clear h₁ h₂ h₃ k₁ k₂ k₃; grind
      _ = 0 := by rw [k₁,h₁]; grind
  have Q : 7*n^2+2*(m*g+n)*h+h^2 = 0 := by
    calc
      _ = ((m*a+n)^2+(m*b+n)^2+(m*c+n)^2+(m*d+n)^2+
          (m*e+n)^2+(m*f+n)^2+(m*g+n+h)^2) -
          m^2*(a^2+b^2+c^2+d^2+e^2+f^2+g^2) - 2*m*n*(a+b+c+d+e+f+g) :=
        by clear h₁ h₂ h₃ k₁ k₂ k₃ H; grind
      _ = 0 := by rw [k₂,h₁,h₂]; clear h₃ k₁ k₂ k₃ H; grind
  have C : 7*n^3+3*(m*g+n)^2*h+3*(m*g+n)*h^2+h^3 = 0 := by
    calc
      _ = ((m*a+n)^3+(m*b+n)^3+(m*c+n)^3+(m*d+n)^3+
          (m*e+n)^3+(m*f+n)^3+(m*g+n+h)^3) -
          m^3*(a^3+b^3+c^3+d^3+e^3+f^3+g^3) -
          3*m^2*n*(a^2+b^2+c^2+d^2+e^2+f^2+g^2) - 3*m*n^2*(a+b+c+d+e+f+g) :=
        by clear h₁ h₂ h₃ k₁ k₂ k₃ H Q; grind
      _ = 0 := by rw [k₃,h₁,h₂,h₃]; clear h₁ h₂ h₃ k₁ k₂ k₃ H Q; grind
  clear h₁ h₂ h₃ k₁ k₂ k₃
  refine ⟨H,?_,?_⟩
  · unfold variance
    have hh : h = -7*n := by clear C Q; grind
    rw [hh] at Q ⊢
    clear C H hh
    grind
  · unfold third
    have hh : h = -7*n := by clear C Q; grind
    rw [hh] at C ⊢
    clear Q H hh
    grind

theorem nz {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun he => hb ((Field.of_mul_eq_zero he).resolve_left ha)

variable {x y z : P → F} {u v : F}

theorem seventh (h2 : (2:F) ≠ 0) (hc : (-49*28:F) ≠ 0)
    (hx : Centered x) (hy : Centered y) (hi : ∀ i j, y i = y j → i = j)
    (hn : ∀ i, x i ≠ 0) {a b c d e f g : P} {l : F × F}
    (hh : [a,b,c,d,e,f,g].Nodup)
    (ha : inc x y a l) (hb : inc x y b l) (h₃ : inc x y c l)
    (hd : inc x y d l) (he : inc x y e l) (hf : inc x y f l) : inc x y g l := by
  have hy' := hy a b c d e f g hh
  unfold inc at *
  have hm : l.1 ≠ 0 := by
    intro hz
    have h := hi a b (by rw [ha,hb,hz]; grind)
    simp [h] at hh
  let h := y g-(l.1*x g+l.2)
  have hg : y g = l.1*x g+l.2+h := by unfold h; grind
  rw [ha,hb,h₃,hd,he,hf,hg] at hy'
  obtain ⟨_,hq,ht⟩ := shift_moments _ _ _ _ _ _ _ _ _ _ (hx a b c d e f g hh) hy'
  have hr := nz hm (hn g)
  have hp : (l.1*x g)^3 ≠ 0 := by
    rw [show (l.1*x g)^3 = (l.1*x g)*(l.1*x g)*(l.1*x g) by grind]
    exact nz (nz hr hr) hr
  apply Classical.byContradiction
  intro hne
  have hs : h ≠ 0 := by
    intro hz
    exact hne (by rw [hg,hz]; grind)
  exact moment_obstruction _ _ hs h2 (nz hc hp) hq ht

theorem all_ratios (h2 : (2:F) ≠ 0) (hc : (-49*28:F) ≠ 0)
    (hx : Centered x) (hy : Centered y) (hn : ∀ i, x i ≠ 0)
    (hi : ∀ i j, x i = x j → i = j) (hj : ∀ i j, y i = y j → i = j)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Mixed x y z u v)
    {a b c d e f g : P} (hh : [a,b,c,d,e,f,g].Nodup) :
    pair x a b c d*pair y a c b d = pair x a c b d*pair y a b c d := by
  apply Classical.byContradiction
  intro hne
  have hd : pair x a b c d*pair y a c b d-pair x a c b d*pair y a b c d ≠ 0 :=
    fun ht => hne (by grind)
  obtain ⟨l,he,hf,hg,hs⟩ := six_pairs hi hj hu hv h hh hd
  have H {i j k r : P} (hp : [e,f,g,i,j,k,r].Nodup)
      (h₁ : inc x y i l) (h₂ : inc x y j l) (h₃ : inc x y k l) : inc x y r l :=
    seventh h2 hc hx hy hj hn hp he hf hg h₁ h₂ h₃
  have hall : inc x y a l ∧ inc x y b l ∧ inc x y c l ∧ inc x y d l := by
    simp at hh
    rcases hs with ⟨ha,hb,hc'⟩|⟨ha,hb,hd'⟩|⟨ha,hc',hd'⟩|⟨hb,hc',hd'⟩
    · exact ⟨ha,hb,hc',H (by simp; grind) ha hb hc'⟩
    · exact ⟨ha,hb,H (by simp; grind) ha hb hd',hd'⟩
    · exact ⟨ha,H (by simp; grind) ha hc' hd',hc',hd'⟩
    · exact ⟨H (by simp; grind) hb hc' hd',hb,hc',hd'⟩
  obtain ⟨ha,hb,hc',hd'⟩ := hall
  unfold inc at ha hb hc' hd'
  apply hne
  unfold pair
  rw [ha,hb,hc',hd']
  clear hne hd
  grind

end Septic.SurfaceCubics
