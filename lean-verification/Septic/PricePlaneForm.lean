import Septic.PricePlaneRoot
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Записка 58. §§3–4. Симметрическое уравнение и старший коэффициент его ограничения. -/
namespace Septic.Price
open Polynomial
namespace Plane
variable {M : Type} [Field M]

def form {A : Type} [CommRing A] (r : ℕ) (c x y z : A) :=
  x^r*x^r + y^r*y^r + z^r*z^r + c * (x^r*y^r + y^r*z^r + z^r*x^r)

theorem map_form {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (r : ℕ) (c x y z : A) :
    φ (form r c x y z) = form r (φ c) (φ x) (φ y) (φ z) := by
  simp only [form,map_add,map_mul,map_pow]

def Top (p : M[X]) (n : ℕ) (a : M) := p.natDegree ≤ n ∧ p.coeff n = a

variable {p q : M[X]} {a b : M} {n m : ℕ}

theorem Top.add (hp : Top p n a) (hq : Top q n b) : Top (p+q) n (a+b) :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1,by rw [coeff_add,hp.2,hq.2]⟩

theorem Top.mul (hp : Top p n a) (hq : Top q m b) : Top (p*q) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),
    by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1,hp.2,hq.2]⟩

theorem Top.pow (hp : Top p 1 a) (r : ℕ) : Top (p^r) r (a^r) := by
  unfold Top
  simpa only [mul_one,hp.2] using
    And.intro (natDegree_pow_le_of_le r hp.1) (coeff_pow_of_natDegree_le (m:=r) hp.1)

theorem Top.scale (hp : Top p n a) (c : M) : Top (C c * p) n (c*a) := by
  have hc : Top (C c) 0 c := by simp [Top]
  simpa only [zero_add] using hc.mul hp

theorem affine_top (a b : M) : Top (C a + X*C b) 1 b := by
  have h₁ : Top (C a) 1 0 := by simp [Top]
  have h₂ : Top X 1 (1:M) := by simp [Top]
  have h₃ : Top (C b) 0 b := by simp [Top]
  simpa only [zero_add,one_mul] using h₁.add (h₂.mul h₃)

theorem form_top {x y z : M[X]} {a b u : M} (r : ℕ) (c : M)
    (hx : Top x 1 a) (hy : Top y 1 b) (hz : Top z 1 u) :
    Top (form r (C c) x y z) (r+r) (form r c a b u) := by
  have p := hx.pow r
  have q := hy.pow r
  have t := hz.pow r
  exact (((p.mul p).add (q.mul q)).add (t.mul t)).add
    ((((p.mul q).add (q.mul t)).add (t.mul p)).scale c)

end Plane

end Septic.Price
