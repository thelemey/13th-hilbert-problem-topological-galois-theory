import Septic.PairFiber
import Septic.DifferentialBasis

/-! Записка 49, §7. Направление, меняющее только второй
модуль, коммутирует с инвариантным полем первой кубики.
Его действие сохраняет поле относительных констант. -/
namespace Septic.Deformation
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {F : IntermediateField k M} {p q x y : M}

omit [CharZero M] in
theorem triple (hi : AlgebraicIndependent k ![p,q]) (hp : p ∈ F) (hq : q ∈ F)
    (hx : Transcendental F x) : AlgebraicIndependent k ![p,q,x] := by
  have hh : Set.range ![p,q] ⊆ Set.range (algebraMap F M) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨⟨p,hp⟩,rfl⟩
    · exact ⟨⟨q,hq⟩,rfl⟩
  let e : Fin 3 → Fin 1 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 1, Sum.inl 0]
  have he : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have ht := hi.sumElim_of_tower hh (algebraicIndependent_iff_transcendental.mpr hx)
  have heq : ![p,q,x] = Sum.elim ![x] ![p,q] ∘ e := by funext i; fin_cases i <;> rfl
  rw [heq]
  exact ht.comp _ he

theorem scalar_of_killed (ht : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (D : Derivation F M M) (hn : D ≠ 0) {z : M} (hz : D z = 0) : z ∈ F := by
  have ha : IsAlgebraic F z := by
    by_contra hx
    have hb : IsTranscendenceBasis F ![z] :=
      (algebraicIndependent_iff_transcendental.mpr (show Transcendental F z from hx)
        ).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [ht])
    exact hn (derivation_zero_of_basis hb D (by intro i; fin_cases i; exact hz))
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [hf] at hm
  obtain ⟨a,rfl⟩ := mem_bot.mp hm
  exact a.property

theorem frame (hi : AlgebraicIndependent k ![p,q]) (hp : p ∈ F) (hq : q ∈ F)
    (hm : Algebra.trdeg k M = 3) (hx : Transcendental F x)
    (D : Derivation F M M) (hD : D x = y) (hy : y ≠ 0)
    (he : y^2 = x^3+3*(p/(1728-p))*x+2*(p/(1728-p))) :
    ∃ δ : Derivation k M M, δ p = 0 ∧ δ q = 1 ∧ δ x = 0 ∧ δ y = 0 ∧
      ∀ z, D (δ z) = δ (D z) := by
  have hb : IsTranscendenceBasis k ![p,q,x] :=
    (triple hi hp hq hx).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [hm])
  obtain ⟨d,hd⟩ := coordinates_of_independent hb.1
  let δ := d 1
  have h₀ : δ p = 0 := (hd 0 1).trans (if_neg (by decide))
  have h₁ : δ q = 1 := (hd 1 1).trans (if_pos rfl)
  have h₂ : δ x = 0 := (hd 2 1).trans (if_neg (by decide))
  have h₃ : δ y = 0 := by
    have hh := congrArg δ he
    have hn (n : ℕ) : δ n = 0 := by rw [← map_natCast (algebraMap k M),δ.map_algebraMap]
    have hn' : δ 1728 = 0 := by simpa using hn 1728
    have h2 : δ 2 = 0 := by simpa using hn 2
    have h3 : δ 3 = 0 := by simpa using hn 3
    rw [sq,δ.leibniz,smul_eq_mul,← two_mul] at hh
    simp [δ.leibniz,δ.leibniz_div,δ.leibniz_pow,h₀,h₂,hn',h2,h3,hy] at hh
    exact hh
  let V := D.restrictScalars k
  have vp : V p = 0 := D.map_algebraMap ⟨_,hp⟩
  have vq : V q = 0 := D.map_algebraMap ⟨_,hq⟩
  have vx : V x = y := hD
  have hh : ⁅V,δ⁆ = 0 := by
    apply derivation_zero_of_basis hb
    intro n
    fin_cases n <;> simp [Derivation.commutator_apply,vp,vq,vx,h₀,h₁,h₂,h₃]
  exact ⟨δ,h₀,h₁,h₂,h₃,fun z => sub_eq_zero.mp
    (show V (δ z) - δ (V z) = 0 by rw [← Derivation.commutator_apply,hh,Derivation.zero_apply])⟩

end Septic.Deformation
