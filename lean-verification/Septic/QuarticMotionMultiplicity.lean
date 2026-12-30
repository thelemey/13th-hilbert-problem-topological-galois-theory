import Septic.QuarticMotionIdealRatio
import Septic.QuarticMotionParameter

/-! Записка 62. §8. Кратность в точке и начальный член каждого ненулевого элемента. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M}
    {I : Ideal A} {e : A →ₐ[k] k} {R : IntermediateField k M}
    {h : M} {x y : A} {m n : ℕ}
variable {V : ValuationSubring M} {σ : R →+* Resid V}

def MultiplicityAt (e : A →ₐ[k] k) (x : A) (n : ℕ) :=
  x ∈ RingHom.ker e ^ n ∧ x ∉ RingHom.ker e ^ (n+1)

theorem Parameter.multiplicity (hp : Parameter V R h)
    (ht : ∀ a : A, ∀ n : ℕ, a ∈ RingHom.ker e ^ n ↔ (a : M) / h^n ∈ V)
    (hm : (x : M) ∈ R) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Resid V), MultiplicityAt e x n ∧
      InitialForm (RingHom.id (Resid V)) h (x : M) n u := by
  obtain ⟨n,⟨u,hu,hr⟩,_⟩ := hp.order _ hm (fun h => hx (Subtype.ext h))
  have hi : InitialForm (RingHom.id (Resid V)) h (x : M) n u :=
    ⟨hu,_,hr,(mul_div_cancel₀ _ (zpow_ne_zero _ hp.nonzero)).symm⟩
  have ha := (ht x 0).mp (by rw [pow_zero,Ideal.one_eq_top];trivial)
  rw [pow_zero,div_one] at ha
  have hb : ∃ t, Reduces V (x : M) t := ⟨_,⟨_,ha⟩,rfl,rfl⟩
  obtain ⟨_,hb⟩ := hb
  lift n to ℕ using hi.nonnegative hp.nonzero hp.centered hb
  rw [zpow_natCast] at hr
  refine ⟨n,u,⟨(ht x n).mpr (reduces_mem hr),?_⟩,hi⟩
  intro hc
  exact hu (hr.unique (order_drop hp.nonzero hp.centered ((ht x _).mp hc)))

theorem Parameter.fraction (hp : Parameter V R h)
    (ht : ∀ a : A, ∀ n : ℕ, a ∈ RingHom.ker e ^ n ↔ (a : M) / h^n ∈ V)
    (hm : ∀ a : A, (a : M) ∈ R) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (n m : ℕ) (u : Resid V), MultiplicityAt e x n ∧ MultiplicityAt e y m ∧
      InitialForm (RingHom.id (Resid V)) h ((x : M)/y) ((n : ℤ)-m) u ∧
      ((x : M)/y ∈ V ↔ m ≤ n) := by
  obtain ⟨n,a,hn,h₁⟩ := hp.multiplicity ht (hm x) hx
  obtain ⟨m,b,hm',h₂⟩ := hp.multiplicity ht (hm y) hy
  have hd := h₁.div hp.nonzero h₂
  refine ⟨n,m,a/b,hn,hm',hd,?_⟩
  constructor
  · intro h
    have hu : ∃ u, Reduces V ((x:M)/y) u := ⟨_,⟨_,h⟩,rfl,rfl⟩
    obtain ⟨_,hu⟩ := hu
    have := hd.nonnegative hp.nonzero hp.centered hu
    omega
  intro h
  rcases h.eq_or_lt with rfl|hl
  · have hh := hd.shifted hp.nonzero
    rw [sub_self,zpow_zero,div_one] at hh
    exact reduces_mem hh
  exact reduces_mem (hd.positive hp.centered (by omega))

end Septic.QuarticMotion
