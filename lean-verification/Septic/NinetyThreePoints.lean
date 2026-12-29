import Septic.NinetySpectralData

/-! Записка 52. Переход от трёх спектров к глобальному сечению без выбора остальных образующих. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}
variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)
variable {a₂ a₄ a₇ : ℤ} (hR : Realizes k ι a₂ a₄ a₇)
include m₀ hR

theorem Realizes.profile (B : Layers l s) :
    ∃ ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix ι ι k, Profile B (descended ρ) a₂ a₄ a₇ := by
  obtain ⟨φ,_⟩ := m₀.properties.2.2.2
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
  obtain ⟨p,x,hp,hx,hP⟩ := spectral_point (ι:=ι) m₀ φ w₂ (m₀.index_two ht)
  obtain ⟨q,y,hq,hy,hQ⟩ := spectral_point (ι:=ι) m₀ φ w₄ (m₀.index_four hf)
  obtain ⟨r,t,hr,ht',hT⟩ := spectral_point (ι:=ι) m₀ φ w₇ (m₀.index_seven (hinv w₇ h₇))
  obtain ⟨R,h₁,h₂',h₃⟩ := hR p q r x y t hp hq hr hx hy ht'
  let ρ := R.comp φ.symm.toMonoidHom
  haveI := m₀.properties.2.1
  refine ⟨ρ,?_,?_,?_⟩
  · intro w hw
    obtain ⟨P,hP'⟩ := hP R 1 a₂ h₁
    have hu : Value w s (branch l) := finite_value B.two_mem hw
    have ho := full_orbit m₀.properties.1 (shift_transcendental m₀.trans (branch l))
      (shift_parameter s (branch l)) (small_iff.mpr ht) w (small_iff.mpr hu)
    obtain ⟨Q,hQ'⟩ := transport_length ρ ho P 1
    exact ⟨Q,hQ'.trans hP'⟩
  · intro w hw
    obtain ⟨P,hP'⟩ := hQ R 1 a₄ h₂'
    have hu : Value w s 0 := finite_value B.four_mem hw
    have ho := full_orbit m₀.properties.1 (shift_transcendental m₀.trans (0:k))
      (shift_parameter s (0:k)) (small_iff.mpr hf) w (small_iff.mpr hu)
    obtain ⟨Q,hQ'⟩ := transport_length ρ ho P 1
    exact ⟨Q,hQ'.trans hP'⟩
  intro w hw
  obtain ⟨P,hP'⟩ := hT R 2 a₇ h₃
  have ho := full_orbit m₀.properties.1 (inverse_transcendental m₀.trans)
    (inverse_parameter k s) (hz w₇ h₇) w (hz w hw)
  obtain ⟨Q,hQ'⟩ := transport_length ρ ho P 2
  exact ⟨Q,hQ'.trans hP'⟩

theorem Realizes.section_exists (B : Layers l s)
    (hp : 1260*a₂ + 630*a₄ + 360*a₇ < (Fintype.card ι : ℤ)*2610) :
    ∃ x ∈ B.sections, x ≠ 0 := by
  obtain ⟨ρ,hρ⟩ := hR.profile m₀ B
  obtain ⟨_,_,F⟩ := representation_frame ρ m₀.properties.1 m₀.trans B
  obtain ⟨_,_,_,hm,hj⟩ := F.positive_euler m₀ (uniform_action ρ) hρ hp
  exact hm.1.section hj

end Septic.Ninety
