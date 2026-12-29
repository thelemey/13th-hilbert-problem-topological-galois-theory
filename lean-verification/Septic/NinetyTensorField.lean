import Septic.RegularTensor

/-! Записка 52. Сохранение полевого тензорного произведения при добавлении общего параметра. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {P A K B T : Type} [Field P] [Field A] [Field K] [Field B] [Field T]
    [Algebra P K] [Algebra P A] [Algebra A T] [Algebra P T] [IsScalarTower P A T]
    [Algebra A B] [Algebra P B] [IsScalarTower P A B]

theorem field_of_onto {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (h : IsField R) (f : R →+* S) (hf : Function.Surjective f) : IsField S := by
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hf x
  obtain ⟨z,hz⟩ := h.mul_inv_cancel (show y ≠ 0 from fun e => hx (by rw [e,map_zero]))
  exact ⟨f z,by rw [← map_mul,hz,map_one]⟩

theorem enlarge_tensor (f : K →ₐ[P] B) [Algebra.IsAlgebraic P K]
    (hb : adjoin A (Set.range f) = ⊤) (ht : IsField (K ⊗[P] T)) :
    IsField (B ⊗[A] T) := by
  let L : B →ₐ[A] (B ⊗[A] T) := Algebra.TensorProduct.includeLeft
  let R : T →ₐ[A] (B ⊗[A] T) := Algebra.TensorProduct.includeRight
  let φ : K ⊗[P] T →ₐ[P] (B ⊗[A] T) :=
    Algebra.TensorProduct.lift ((L.restrictScalars P).comp f) (R.restrictScalars P)
      (fun _ _ => Commute.all _ _)
  have he (x : K) (y : T) : φ (x ⊗ₜ[P] y) = L (f x) * R y := rfl
  have hr (y : T) : R y ∈ φ.range :=
    ⟨1 ⊗ₜ[P] y,by change φ (1 ⊗ₜ[P] y) = R y; rw [he,map_one,map_one,one_mul]⟩
  have hl (x : B) : L x ∈ φ.range := by
    have hh : x ∈ Algebra.adjoin A (Set.range f) := by
      have ha (z : B) (hz : z ∈ Set.range f) : IsAlgebraic A z := by
        obtain ⟨r,rfl⟩ := hz
        exact ((Algebra.IsAlgebraic.isAlgebraic (R:=P) r).algHom f).tower_top A
      rw [← adjoin_algebraic_toSubalgebra ha,hb]
      trivial
    induction hh using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨r,rfl⟩ := hx
      exact ⟨r ⊗ₜ[P] 1,by change φ (r ⊗ₜ[P] 1) = L (f r); rw [he,map_one,mul_one]⟩
    | algebraMap a =>
      rw [L.commutes,← R.commutes]
      exact hr _
    | add _ _ _ _ hx hy => rw [map_add]; exact φ.range.add_mem hx hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact φ.range.mul_mem hx hy
  apply field_of_onto ht φ.toRingHom
  intro u
  change u ∈ φ.range
  induction u with
  | zero => exact φ.range.zero_mem
  | add _ _ hx hy => exact φ.range.add_mem hx hy
  | tmul x y =>
    have hh := φ.range.mul_mem (hl x) (hr y)
    change (x ⊗ₜ[A] (1:T)) * ((1:B) ⊗ₜ[A] y) ∈ φ.range at hh
    simpa only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using hh

end Septic.Ninety
