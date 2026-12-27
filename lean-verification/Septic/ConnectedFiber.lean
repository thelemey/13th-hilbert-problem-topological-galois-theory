import Septic.SevenCopies
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Записка 39, §§2–3. Критерий геометрической связности на уровне
спектров полей функций после смены поля констант. -/
namespace Septic
open PrimeSpectrum IntermediateField Module
open scoped TensorProduct IntermediateField

theorem disconnected_of_idempotent {R : Type} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (h₀ : e ≠ 0) (h₁ : e ≠ 1) :
    ¬ ConnectedSpace (PrimeSpectrum R) := by
  intro h
  have hh := isClopen_basicOpen_of_mul_add e (1-e)
    (by rw [mul_sub,mul_one,he.eq,sub_self]) (add_sub_cancel _ _)
  have hn : (basicOpen e : Set (PrimeSpectrum R)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hz
    apply h₀
    apply basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
    rw [basicOpen_zero]
    exact TopologicalSpace.Opens.ext hz
  apply h₁
  apply basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
  rw [basicOpen_one]
  exact TopologicalSpace.Opens.ext (hh.eq_univ hn)

theorem disconnected_of_product {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {n : ℕ} (hn : 1 < n) (f : (Fin n → S) →+* R) (hf : Function.Injective f) :
    ¬ ConnectedSpace (PrimeSpectrum R) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hj : j ≠ i := fun h => zero_ne_one (congrArg Fin.val h.symm)
  let e : Fin n → S := fun k => if k = i then 1 else 0
  have he : IsIdempotentElem e := by
    change e * e = e
    ext k
    by_cases h : k = i <;> simp [e,h]
  apply disconnected_of_idempotent (he.map f)
  · intro h
    have hh := congrFun (hf (h.trans (map_zero f).symm)) i
    simp [e] at hh
  · intro h
    have hh := congrFun (hf (h.trans (map_one f).symm)) j
    simp [e,hj] at hh

def GeomConnected (C E : Type) [Field C] [Field E] [Algebra C E] : Prop :=
  ConnectedSpace (PrimeSpectrum (E ⊗[C] AlgebraicClosure C))

variable {C E K : Type} [Field C] [Field E] [Field K] [Algebra C E]
    [Algebra C K] [CharZero C]

theorem connected_iff_relative (K : Type) [Field K] [Algebra C K]
    [IsAlgClosed K] [Algebra.IsAlgebraic C K] :
    ConnectedSpace (PrimeSpectrum (E ⊗[C] K)) ↔ algebraicClosure C E = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    by_contra hn
    let B := C⟮x⟯
    letI : FiniteDimensional C B := adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp hx)
    have hb : 1 < finrank C B := by
      have hh := finrank_pos (R := C) (M := B)
      have hh' : finrank C B ≠ 1 := fun he =>
        hn ((IntermediateField.finrank_eq_one_iff.mp he : B = ⊥) ▸
          (show x ∈ B from mem_adjoin_simple_self C x))
      omega
    obtain ⟨e⟩ := split_tensor K (show finrank C B = finrank C B from rfl)
    let g : K ⊗[C] B →ₐ[C] K ⊗[C] E :=
      Algebra.TensorProduct.map (AlgHom.id C K) B.val
    have hg : Function.Injective g := TensorProduct.map_injective_of_flat_flat
      (LinearMap.id : K →ₗ[C] K) B.val.toLinearMap Function.injective_id B.val.injective
    let w := Algebra.TensorProduct.comm C K E
    exact disconnected_of_product hb
      (w.toRingEquiv.toRingHom.comp (g.toRingHom.comp e.symm.toRingEquiv.toRingHom))
      (w.injective.comp (hg.comp e.symm.injective)) h
  · intro hc
    letI := regular_tensor_domain hc K
    infer_instance

theorem geomConnected_iff :
    GeomConnected C E ↔ algebraicClosure C E = ⊥ :=
  connected_iff_relative (AlgebraicClosure C)

end Septic
