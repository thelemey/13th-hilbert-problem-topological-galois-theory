import Septic.MotionsDiscriminant

/-! Записка 61. §8. Каждый корень общего слоя трансцендентен. Пара порождающих функций разделяет все его точки. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem Family.in_generic_fiber (h : Family k n m f) (ht : Transcendental M t)
    (hu : u ∈ (pencilPoly n f t).roots) : Transcendental M u ∧ aeval u f / u^n = t := by
  have he := (mem_roots'.mp hu).2
  rw [IsRoot,pencil_eval,sub_eq_zero] at he
  have hn : u ≠ 0 := by
    intro hz
    rw [hz,← eval_map_algebraMap,← coeff_zero_eq_eval_zero,coeff_map,h.base,map_one,zero_pow (h.pos.trans h.lt).ne',mul_zero] at he
    exact one_ne_zero he
  have hv := (div_eq_iff (pow_ne_zero n hn)).mpr he
  refine ⟨?_,hv⟩
  have hr : Transcendental M (aeval u⁻¹ f.reverse) := by
    rwa [reversed_input hn,h.degree,hv]
  exact fun ha => (transcendental_aeval_iff.mp hr).1 ha.inv

theorem separate_by_pair [IsAlgClosed Ω] (hu : Transcendental M u) (hv : Transcendental M z)
    (hj : u ∈ M⟮aeval u f / u^n, aeval u P / aeval u Q⟯)
    (hf : aeval u f / u^n = aeval z f / z^n)
    (hb : aeval u P / aeval u Q = aeval z P / aeval z Q) : u = z := by
  obtain ⟨σ,rfl⟩ := Descent.move_transcendental hu hv
  suffices hh : σ u = u from hh.symm
  have ht (a) (ha : a ∈ M⟮aeval u f / u^n, aeval u P / aeval u Q⟯) : σ a = a := by
    induction ha using adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl|ha
      · rw [map_div₀,map_pow,← aeval_algHom_apply,hf]
      obtain rfl := Set.mem_singleton_iff.mp ha
      rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,hb]
    | algebraMap a => exact σ.commutes a
    | add _ _ _ _ ha hb => rw [map_add,ha,hb]
    | inv _ _ ha => rw [map_inv₀,ha]
    | mul _ _ _ _ ha hb => rw [map_mul,ha,hb]
  exact ht _ hj

end Septic.Motions
