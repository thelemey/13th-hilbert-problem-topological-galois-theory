import Septic.SurfaceJet
import Septic.SurfaceRoots

/-! Записка 23, лемма 3 для 14b. На открытом условии простоты
корней числителя коллинеарность вынуждает одну проективную точку. -/
namespace Septic.SurfaceCubics
open Lean.Grind
variable {F : Type} [Field F] {x y z : Seven → F} {u v : F}

def SimpleTest (x : Seven → F) : Prop :=
  ∀ r, numerator (jets x r labels) = 0 → derivative (jets x r labels) ≠ 0

theorem affine_scale (h7 : (7:F) ≠ 0) (hx : Centered x) (hy : Centered y)
    (hj : ∀ i j, y i = y j → i = j)
    {m n : F} (h : ∀ i, y i = m*x i+n) :
    m ≠ 0 ∧ ∀ i, y i = m*x i := by
  have hm : m ≠ 0 := by
    intro he
    exact (by decide : (0:Seven) ≠ 1) (hj 0 1 (by rw [h 0,h 1,he]; grind))
  have hs := (hx 0 1 2 3 4 5 6 (by decide)).1
  have ht := (hy 0 1 2 3 4 5 6 (by decide)).1
  have hn : 7*n = 0 := by
    calc
      _ = y 0+y 1+y 2+y 3+y 4+y 5+y 6 - m*(x 0+x 1+x 2+x 3+x 4+x 5+x 6) := by
        rw [h 0,h 1,h 2,h 3,h 4,h 5,h 6]
        clear hs ht
        grind
      _ = 0 := by rw [hs,ht]; grind
  have he := (Field.of_mul_eq_zero hn).resolve_left h7
  exact ⟨hm,fun i => by rw [h i,he]; grind⟩

theorem no_line (h2 : (2:F) ≠ 0) (h7 : (7:F) ≠ 0) (hc : (-49*28:F) ≠ 0)
    (hx : Centered x) (hy : Centered y) (hn : ∀ i, x i ≠ 0)
    (hi : ∀ i j, x i = x j → i = j) (hj : ∀ i j, y i = y j → i = j)
    (hs : SimpleTest x) (hu : u ≠ 0) (hv : v ≠ 0) (h : Mixed x y z u v) :
    ∃ m, m ≠ 0 ∧ ∀ i, y i = m*x i := by
  rcases normal hi hj (four_eq h2 hc hx hy hn hi hj hu hv h) with
    ⟨m,n,he⟩|⟨r,s,w,hw,he⟩
  · exact ⟨m,affine_scale h7 hx hy hj he⟩
  · obtain ⟨hp,hq⟩ := common_root hy hw he
    exact False.elim (hs r hp hq)

/-- Сопоставление условия с конкретным сертификатом Безу. -/
theorem example_simple (h0 : (105404756927015910 : F) ≠ 0)
    (h : ∀ r, jets x r labels =
      ⟨r^7+r^2+1,7*r^6+2*r,42*r^5+2,210*r^4⟩) : SimpleTest x := by
  intro r hm hn
  rw [h] at hm hn
  have hv : num r 1 0 1 = 0 := by
    simp only [numerator] at hm
    unfold num
    grind
  have hd : -980*r^6-1470*r^4+20*r = 0 := by
    simp only [derivative] at hn
    clear hm hv
    grind
  have he := SurfaceRoots.mobius r
  rw [hv,hd] at he
  exact h0 (by rw [← he]; grind)

end Septic.SurfaceCubics
