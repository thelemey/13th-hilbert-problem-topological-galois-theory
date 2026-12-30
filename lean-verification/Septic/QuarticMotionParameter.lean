import Septic.QuarticMotionChangeParameter

/-! Записка 62. §8. Целочисленный порядок без выбора поля коэффициентов. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

variable {k : Type} [Field k] [Algebra k M] {T : IntermediateField k M}

structure Parameter (V : ValuationSubring M) (T : IntermediateField k M) (h : M) : Prop where
  mem : h ∈ T
  nonzero : h ≠ 0
  centered : Reduces V h 0
  order : ∀ x ∈ T, x ≠ 0 → ∃! n : ℤ, ∃ t : Resid V, t ≠ 0 ∧ Reduces V (x / h^n) t

theorem Uniform.parameter {G : IntermediateField T M} {σ : T →+* Resid V}
    (H : Uniform σ h G) : Parameter V (G.restrictScalars k) h := by
  refine ⟨H.mem,H.nonzero,H.centered,?_⟩
  intro z hz hn
  obtain ⟨n,a,ha⟩ := H.expansion z hz hn
  have ha' : σ a ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha.1
  refine ⟨n,⟨σ a,ha',ha.shifted H.nonzero⟩,?_⟩
  rintro m ⟨b,hb,hr⟩
  have he (j : ℤ) (t : Resid V) (ht : t ≠ 0) (hu : Reduces V (z / h^j) t) :
      InitialForm (RingHom.id (Resid V)) h z j t :=
    ⟨ht,_,hu,(mul_div_cancel₀ _ (zpow_ne_zero _ H.nonzero)).symm⟩
  exact ((he m b hb hr).unique H.nonzero H.centered
    (he n (σ a) ha' (ha.shifted H.nonzero))).1

theorem Parameter.less {S : IntermediateField k M} (H : Parameter V T h)
    (hST : S ≤ T) (hh : h ∈ S) : Parameter V S h :=
  ⟨hh,H.nonzero,H.centered,fun z hz => H.order z (hST hz)⟩

end Septic.QuarticMotion
