import Septic.MotionsChartPolynomial

/-! Записка 61. §6. Инвариантность функции на главном открытом множестве влечёт инвариантность числителя. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}
variable {B : Finset (MvPolynomial T k)} {p : T}
variable {F : (Fin n → k) → k}

def ChartRegular (D : ℕ) (p : T) (F : (Fin n → k) → k) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous (D*r) ∧
    ∀ x : Fin n → k, orbitValues T x p ≠ 0 → F x = aeval x P / orbitValues T x p ^ r

def ChartFixed (G : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) (p : T)
    (F : (Fin n → k) → k) : Prop :=
  ∀ x : Fin n → k, orbitValues T x p ≠ 0 →
    ∀ g : G, F (fun l => x (g.val l) - x (g.val i)) = F x

theorem eq_on_chart [Infinite k] (hp : p.val ≠ 0)
    (he : ∀ x : Fin n → k, orbitValues T x p ≠ 0 → aeval x P = aeval x Q) : P = Q := by
  apply mul_right_cancel₀ hp
  apply MvPolynomial.funext
  intro x
  change aeval x (P*p.val) = aeval x (Q*p.val)
  rw [map_mul,map_mul]
  by_cases hn : aeval x p.val = 0
  · rw [hn,mul_zero,mul_zero]
  rw [he x hn]

theorem FullSystem.numerator [Infinite k] (h : FullSystem G i D T)
    (hp : p.val ≠ 0) (hf : ChartFixed G i p F)
    (he : ∀ x : Fin n → k, orbitValues T x p ≠ 0 → F x = aeval x P / orbitValues T x p ^ r) :
    OrbitFixed G i P := by
  intro g
  apply eq_on_chart hp
  intro x hx
  let z := fun l => x (g.val l) - x (g.val i)
  have hz : orbitValues T z p = orbitValues T x p := (h.1 p.property).1.eval x g
  have hh : F z = F x := hf x hx g
  rw [he z (hz.symm ▸ hx),he x hx,hz] at hh
  unfold basedPull
  rw [comp_aeval_apply]
  simp only [map_sub,aeval_X]
  exact (div_left_inj' (pow_ne_zero _ hx)).mp hh

theorem FullSystem.chart_fixed (h : FullSystem G i D T) (Q : MvPolynomial T k)
    (he : ∀ x : Fin n → k, orbitValues T x p ≠ 0 → F x = aeval (orbitRatios x p) Q) :
    ChartFixed G i p F := by
  intro x hx g
  let z := fun l => x (g.val l) - x (g.val i)
  have hz (q : T) : orbitValues T z q = orbitValues T x q := (h.1 q.property).1.eval x g
  have hr : orbitRatios z p = orbitRatios x p := by
    funext q
    rw [orbitRatios,orbitRatios,hz,hz]
  change F z = F x
  rw [he z (by rw [hz]; exact hx),he x hx,hr]

end Septic.Motions
