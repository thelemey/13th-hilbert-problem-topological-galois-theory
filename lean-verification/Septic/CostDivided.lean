import Septic.CostPlaneTangent

/-! Записка 60. §4. Разделённые разности степеней и тождество с присоединённой матрицей над кольцом. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {R : Type} [CommRing R]

def divided (x y : R) : ℕ → R
  | 0 => 1
  | n+1 => x^(n+1) + y*divided x y n

theorem divided_mul (x y : R) (n : ℕ) :
    divided x y n * (x-y) = x^(n+1) - y^(n+1) := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided,add_mul,mul_assoc,ih]
    ring

theorem divided_value {S : Type} [CommRing S] (f : R →+* S) {x y : R} {z : S}
    (hx : f x = z) (hy : f y = z) (n : ℕ) :
    f (divided x y n) = ((n:S)+1) * z^n := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided,map_add,map_pow,map_mul,hx,hy,ih,Nat.cast_succ]
    ring

theorem adjugate_mem {I : Type} [Fintype I] [DecidableEq I] {J : Ideal R}
    {B : Matrix I I R} {u : I → R} (h : ∀ i, B.mulVec u i ∈ J) (i : I) :
    B.det * u i ∈ J := by
  have he : B.adjugate.mulVec (B.mulVec u) i ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left (B.adjugate i j) (h j)
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  exact he

end Septic.Cost
