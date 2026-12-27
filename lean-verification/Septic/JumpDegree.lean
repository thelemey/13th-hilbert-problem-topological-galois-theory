import Septic.ConstantTower
import Septic.Directions

/-! Записка 42, теорема 2. Делимость при скачке индекса.
Сравниваем два пути E ⊂ M ⊂ P и E ⊂ F ⊂ P, где P = MF.
В этом доказательстве не требуется строить диагональную подгруппу. -/
namespace Septic
open Module IntermediateField

variable {k E M F P : Type} [Field k] [Field E] [Field M] [Field F] [Field P]
    [Algebra k E] [Algebra k M] [Algebra k F] [Algebra k P]
    [Algebra E M] [Algebra E F] [Algebra E P] [Algebra M P] [Algebra F P]
    [IsScalarTower E M P] [IsScalarTower E F P]
    {δ : Derivation k E E} {d : Derivation k M M} {η : Derivation k F F}
    {D : Derivation k P P}

theorem constant_square (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η)
    (hu : ExtendsDerivation d D) (hv : ExtendsDerivation η D) :
    finrank (constants δ) hm.field * finrank (constants d) hu.field =
      finrank (constants δ) hf.field * finrank (constants η) hv.field :=
  (hm.tower_degree hu).symm.trans (hf.tower_degree hv)

theorem equal_sides [FiniteDimensional E M] (he : finrank E M = finrank F P) :
    finrank M P = finrank E F := by
  apply Nat.mul_left_cancel (show 0 < finrank E M from finrank_pos)
  rw [finrank_mul_finrank,he,mul_comm (finrank F P),finrank_mul_finrank]

theorem degree_A7 [IsGalois E M] [FiniteDimensional E M] (ρ : A7 ≃* (M ≃ₐ[E] M)) :
    finrank E M = 2520 := by
  rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr ρ.toEquiv,order_A7]

variable [CharZero E] [CharZero M] [CharZero F]
    [IsGalois E M] [IsGalois F P] [FiniteDimensional E M] [FiniteDimensional F P]
    [FiniteDimensional E F]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hm : ExtendsDerivation δ d) (hf : ExtendsDerivation δ η)
    (hu : ExtendsDerivation d D) (hv : ExtendsDerivation η D)
    {A : IntermediateField E M} {B : IntermediateField F P}

include ρ τ hu in
theorem jump_degree (ha : finrank E A = 7)
    (hz : directionIndex hm A = 0) (hs : directionIndex hv B = 6) :
    FiniteDimensional (constants δ) hf.field ∧
      2520 * finrank (constants δ) hf.field ∣ finrank E F := by
  have hn : ¬NewConstant E d := by
    intro hn
    have := (directionIndex_six_iff ρ hm A ha).mpr hn
    omega
  have hn' : NewConstant F D := by
    by_contra he
    have := directionIndex_zero τ hv B he
    omega
  have he := constant_square hm hf hu hv
  rw [hm.no_new hn,IntermediateField.finrank_bot,one_mul,
    (constants_full τ hv hn').2.1,mul_comm] at he
  letI := FiniteDimensional.trans E F P
  letI := FiniteDimensional.right E M P
  have hh := hu.degree_dvd.2
  rw [he,equal_sides ((degree_A7 ρ).trans (degree_A7 τ).symm)] at hh
  exact ⟨hf.degree_dvd.1,hh⟩

end Septic
