import Septic.SignedSum
import Septic.SimplePoles

/-! Записка 43, лемма 4. Два столбца l и tl независимы
по модулю любых четырёх столбцов над меньшим полем. -/
namespace Septic
open Finset

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [CharZero Ω]
    {l : Label → Ω} {t : Label → F}

theorem signed_minor (h : SeparateSigns F l) (hi : Function.Injective t)
    {c d : Label → F} {i : Label} (hc : c i ≠ 0) (hd : d i = 0) (hn : d ≠ 0) :
    signedSum l c * signedSum l (fun j => t j*d j) ≠
      signedSum l (fun j => t j*c j) * signedSum l d := by
  intro he
  obtain ⟨σ,hs,hf⟩ := h.2 i
  have fix (u : Label → F) (hu : u i = 0) : σ (signedSum l u) = signedSum l u := by
    have hz := signed_difference i hs hf u
    rw [hu,map_zero,mul_zero,zero_mul] at hz
    exact (sub_eq_zero.mp hz).symm
  have he' := congrArg σ he
  rw [map_mul,map_mul,fix d hd,fix (fun j => t j*d j) (by simp [hd])] at he'
  have hc' := signed_difference i hs hf c
  have ht := signed_difference i hs hf (fun j => t j*c j)
  rw [map_mul] at ht
  apply signed_not_proportional h hi hn hd
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero : (2:Ω) ≠ 0)
    ((map_ne_zero (algebraMap F Ω)).mpr hc)) (h.1 i))
  linear_combination he - he' - (signedSum l (fun j => t j*d j)) * hc' + signedSum l d * ht

omit [CharZero Ω] in
theorem annihilator_four (v : Fin 4 → Label → F) (i : Label) :
    ∃ c : Label → F, c ≠ 0 ∧ c i = 0 ∧ ∀ j, ∑ k, c k * v j k = 0 := by
  let e (j : Label) : F := if j = i then 1 else 0
  obtain ⟨c,hc,he⟩ := annihilator_five (Fin.cons e v)
  have hz : ∑ j, c j * e j = 0 := he 0
  exact ⟨c,hc,by simpa [e] using hz,fun j => he j.succ⟩

end Septic
