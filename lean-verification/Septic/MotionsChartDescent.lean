import Septic.MotionsChartFixed

/-! Записка 61. §6. Спуск регулярных функций на стандартных картах проективного фактора. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}
variable {B : Finset (MvPolynomial T k)} {p : T}
variable {F : (Fin n → k) → k}

theorem QuotientModel.chart [Infinite k] (h : QuotientModel G i e T B) (p : T)
    (F : (Fin n → k) → k) :
    ChartRegular (Fintype.card G * e) p F ∧ ChartFixed G i p F ↔
      ∃ Q : MvPolynomial T k,
        ∀ x : Fin n → k, orbitValues T x p ≠ 0 → F x = aeval (orbitRatios x p) Q := by
  constructor
  · rintro ⟨⟨r,P,hd,he⟩,hf⟩
    by_cases hz : p.val = 0
    · exact ⟨0,fun x hx => (hx (by rw [orbitValues,hz,map_zero])).elim⟩
    have hu := h.system.numerator hz hf he
    obtain ⟨Q,hQ,hq⟩ := h.graded.mp (show P ∈ invForms k G i (Fintype.card G * e * r)
      from ⟨hu,hd⟩)
    exact ⟨Q,fun x hx => by rw [he x hx,chart_fraction hQ,hq]⟩
  rintro ⟨Q,he⟩
  refine ⟨?_,h.system.chart_fixed Q he⟩
  obtain ⟨r,R,hR,hr⟩ := chart_polynomial p Q
  refine ⟨r,_,(h.system.substitute hR).2,?_⟩
  intro x hx
  rw [he x hx,eval_orbit_comp,eq_div_iff (pow_ne_zero _ hx)]
  exact hr k (orbitValues T x) hx

theorem QuotientModel.chart_points [Infinite k] [IsAlgClosed M] (h : QuotientModel G i e T B)
    (p : T) (u : T → M) :
    (u p = 1 ∧ ∀ Q ∈ B, aeval u Q = 0) ↔
      ∃ x : Fin n → M, orbitValues T x p ≠ 0 ∧ orbitRatios x p = u := by
  constructor
  · rintro ⟨hp,hu⟩
    obtain ⟨x,_,rfl⟩ := (h.system.geometric h.pos h.equations u).mp hu
    exact ⟨x,hp ▸ one_ne_zero,funext fun q => by rw [orbitRatios,hp,div_one]⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨div_self hx,fun Q hQ => ?_⟩
  obtain ⟨m,hm⟩ := h.equations.homogeneous Q hQ
  change aeval (fun q => orbitValues T x q / orbitValues T x p) Q = 0
  simp only [div_eq_inv_mul,scale_form hm,h.equations.vanish x Q hQ,mul_zero]

theorem QuotientModel.chart_unique [Infinite k] [IsAlgClosed k]
    (h : QuotientModel G i e T B) {Q R : MvPolynomial T k}
    (he : ∀ x : Fin n → k, orbitValues T x p ≠ 0 →
      aeval (orbitRatios x p) Q = aeval (orbitRatios x p) R)
    {u : T → k} (hp : u p = 1) (hu : ∀ A ∈ B, aeval u A = 0) :
    aeval u Q = aeval u R := by
  obtain ⟨x,hx,rfl⟩ := (h.chart_points p u).mp ⟨hp,hu⟩
  exact he x hx

end Septic.Motions
