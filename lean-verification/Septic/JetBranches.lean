import Septic.JetGenerator
import Septic.JetNewton

/-! Записка 40, предложение 5. От различных простых корней в полях
вычетов до одного многочлена, задающего все предписанные струи.
Используются коэффициенты из общего аффинного кольца. -/
namespace Septic
open Module Polynomial IntermediateField
open scoped IntermediateField

variable {R S : Type} [CommRing R] (p : R[X])

theorem branch_jet (m : Ideal R) [m.IsMaximal] (r : ℕ) {u : R ⧸ m}
    (hu : p.eval₂ (Ideal.Quotient.mk m) u = 0)
    (hd : p.derivative.eval₂ (Ideal.Quotient.mk m) u ≠ 0) :
    ∃! a : Jet m r, residue m r a = u ∧
      p.eval₂ (Ideal.Quotient.mk (m^(r+1))) a = 0 := by
  let q := Ideal.Quotient.mk (m^(r+1))
  have he : (residue m r).comp q = Ideal.Quotient.mk m := rfl
  have hu' : (p.map q).eval₂ (residue m r) u = 0 := by
    rw [eval₂_map,he]
    exact hu
  have hd' : (p.map q).derivative.eval₂ (residue m r) u ≠ 0 := by
    rw [derivative_map,eval₂_map,he]
    exact hd
  have h := newton_lift m r (p.map q) u hu' hd'
  simp only [eval_map] at h
  exact h

variable {E A : Type} [Field E] [Field A] [Algebra E A] [FiniteDimensional E A]
    [Finite S] (m : S → Ideal R) [∀ s, (m s).IsMaximal]
    (hm : Function.Injective m) (r : S → ℕ)

include hm in
theorem prescribe_jets (f : R →+* E) (hf : Function.Injective f)
    (ha : finrank E A = 7) {z : A} (hz : z ∉ (⊥ : IntermediateField E A))
    (hp : p.Monic) (hdeg : p.natDegree = 7)
    (hroot : p.eval₂ ((algebraMap E A).comp f) z = 0)
    (x : ∀ s, Fin 7 → R ⧸ m s) (hx : ∀ s, Function.Injective (x s))
    (hs : ∀ s i, p.eval₂ (Ideal.Quotient.mk (m s)) (x s i) = 0 ∧
      p.derivative.eval₂ (Ideal.Quotient.mk (m s)) (x s i) ≠ 0)
    (y : ∀ s, Fin 7 → Jet (m s) (r s))
    (hy : ∃ s, Function.Injective (residue (m s) (r s) ∘ y s)) :
    ∃ a : Fin 7 → R,
      (∀ s i, ∃! b : Jet (m s) (r s), residue (m s) (r s) b = x s i ∧
        p.eval₂ (Ideal.Quotient.mk (m s ^ (r s + 1))) b = 0 ∧
        ∑ j : Fin 7, Ideal.Quotient.mk (m s ^ (r s + 1)) (a j) * b ^ j.val = y s i) ∧
      let u := ∑ j : Fin 7, f (a j) • z^j.val
      u ∈ E⟮z⟯ ∧ u ∉ (⊥ : IntermediateField E A) ∧ (minpoly E u).natDegree = 7 ∧
        p.map f = minpoly E z := by
  choose v hv using fun s i => (branch_jet p (m s) (r s) (hs s i).1 (hs s i).2).exists
  have hv' (s : S) : residue (m s) (r s) ∘ v s = x s := funext fun i => (hv s i).1
  obtain ⟨a,he,hu,hd⟩ := jet_generator m hm r f hf ha hz v y
    (by intro s; rw [hv']; exact hx s) hy
  refine ⟨a,fun s i => ?_,?_,hu,hd,?_⟩
  · refine ⟨v s i,⟨(hv s i).1,(hv s i).2,he s i⟩,?_⟩
    rintro b ⟨h₁,h₂,_⟩
    exact (branch_jet p (m s) (r s) (hs s i).1 (hs s i).2).unique ⟨h₁,h₂⟩ (hv s i)
  · apply E⟮z⟯.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact E⟮z⟯.mul_mem (E⟮z⟯.algebraMap_mem _) (pow_mem (mem_adjoin_simple_self E z) j.val)
  · apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite E z)) (hp.map f)
    · apply minpoly.dvd E z
      rw [aeval_def,eval₂_map]
      exact hroot
    · rw [natDegree_map_eq_of_injective hf,hdeg,generates_seven E ha hz]

end Septic
