import Septic.NinetyHodgeRealize

/-! Записка 52. §4. Выбор собственного пространства для заданного отождествления группы Галуа с A₇. -/
namespace Septic.Ninety
open Finset Matrix Module IntermediateField Pic
open scoped Classical IntermediateField WithZero
namespace Hodge
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s : M} {z : Label → M}

variable [IsAlgClosed k] [CharZero k] [CharZero M]

theorem choose_profile (m₀ : Model l s z) (B : Layers l s)
    (φ : A7 ≃* (M ≃ₐ[k⟮s⟯] M)) :
    ∃ (u : k) (hu : u^2 = -7),
      Profile B (descended ((half hu).comp φ.symm.toMonoidHom)) 4 14 27 := by
  obtain ⟨v₂,h₂⟩ := card_pos.mp (show 0 < B.two.card by rw [B.two_card]; decide)
  obtain ⟨v₄,h₄⟩ := card_pos.mp (show 0 < B.four.card by rw [B.four_card]; decide)
  obtain ⟨v₇,h₇⟩ := card_pos.mp (show 0 < B.seven.card by rw [B.seven_card]; decide)
  let w₂ : Place k M := ⟨v₂,((B.two_mem v₂).mp h₂).1⟩
  let w₄ : Place k M := ⟨v₄,((B.four_mem v₄).mp h₄).1⟩
  let w₇ : Place k M := ⟨v₇,((B.seven_mem v₇).mp h₇).1⟩
  have ht : Value w₂ s (branch l) := finite_value B.two_mem h₂
  have hf : Value w₄ s 0 := finite_value B.four_mem h₄
  have hinv (w : Place k M) (hw : w.val ∈ B.seven) : 1 < w.val s :=
    lt_of_not_ge fun hh => ((B.seven_mem _).mp hw).2.not_ge (order_nonneg _ hh)
  have hz (w : Place k M) (hw : w.val ∈ B.seven) : w.val s⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hinv w hw)
  obtain ⟨p,x,hp,hx,hP⟩ := spectral_point (ι:=Row) m₀ φ w₂ (m₀.index_two ht)
  obtain ⟨q,y,hq,hy,hQ⟩ := spectral_point (ι:=Row) m₀ φ w₄ (m₀.index_four hf)
  obtain ⟨r,t,hr,ht',hT⟩ := spectral_point (ι:=Row) m₀ φ w₇ (m₀.index_seven (hinv w₇ h₇))
  obtain ⟨u,hu,hs⟩ := order_seven hr ht'
  let R := half hu
  have h₁ : HasCost R p x 2 1 4 := ⟨_,order_two hu hp hx,costs.1⟩
  have h₂' : HasCost R q y 4 1 14 := ⟨_,order_four hu hq hy,costs.2.1⟩
  have h₃ : HasCost R r t 7 2 27 := ⟨_,hs,costs.2.2⟩
  let ρ := R.comp φ.symm.toMonoidHom
  haveI := m₀.properties.2.1
  refine ⟨u,hu,?_,?_,?_⟩
  · intro w hw
    obtain ⟨P,hP'⟩ := hP R 1 4 h₁
    have hu : Value w s (branch l) := finite_value B.two_mem hw
    have ho := full_orbit m₀.properties.1 (shift_transcendental m₀.trans (branch l))
      (shift_parameter s (branch l)) (small_iff.mpr ht) w (small_iff.mpr hu)
    obtain ⟨Q,hQ'⟩ := transport_length ρ ho P 1
    exact ⟨Q,hQ'.trans hP'⟩
  · intro w hw
    obtain ⟨P,hP'⟩ := hQ R 1 14 h₂'
    have hu : Value w s 0 := finite_value B.four_mem hw
    have ho := full_orbit m₀.properties.1 (shift_transcendental m₀.trans (0:k))
      (shift_parameter s (0:k)) (small_iff.mpr hf) w (small_iff.mpr hu)
    obtain ⟨Q,hQ'⟩ := transport_length ρ ho P 1
    exact ⟨Q,hQ'.trans hP'⟩
  intro w hw
  obtain ⟨P,hP'⟩ := hT R 2 27 h₃
  have ho := full_orbit m₀.properties.1 (inverse_transcendental m₀.trans)
    (inverse_parameter k s) (hz w₇ h₇) w (hz w hw)
  obtain ⟨Q,hQ'⟩ := transport_length ρ ho P 2
  exact ⟨Q,hQ'.trans hP'⟩

end Hodge

end Septic.Ninety
