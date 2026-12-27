import Septic.SepticGroup

/-! Записка 42, §7. Симметрия кубического шага s³ = c.
Квадрат автоморфизма, вращающего три кубических корня, фиксирует
также определитель Вандермонда исходной септики. -/
namespace Septic
open Polynomial

theorem cube_unity (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ ζ : k, ζ^3 = 1 ∧ ζ ≠ 1 := by
  let p : Polynomial k := X^2 + X + 1
  have hn : p.natDegree = 2 := by unfold p; compute_degree!
  have hh : p.degree ≠ 0 := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)),hn]
    norm_num
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_aeval_eq_zero k p hh
  have he : ζ^2 + ζ + 1 = 0 := by simpa [p] using hζ
  refine ⟨ζ,?_,?_⟩
  · linear_combination (ζ-1)*he
  · intro h
    rw [h] at he
    norm_num at he

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {a b c s : Ω} {x : Label → Ω}

theorem cube_independent (h : AlgebraicIndependent k ![a,b,c]) (hs : s^3 = c) :
    AlgebraicIndependent k ![a,b,s] := by
  obtain ⟨d,hd⟩ := coordinates_of_independent h
  have ha (j) : d j a = if 0 = j then 1 else 0 := hd 0 j
  have hb (j) : d j b = if 1 = j then 1 else 0 := hd 1 j
  have hc : d 2 c = 1 := by simpa using hd 2 2
  have hn : d 2 s ≠ 0 := by
    intro he
    rw [← hs,(d 2).leibniz_pow,he,smul_zero,smul_zero] at hc
    exact zero_ne_one hc
  apply (wedge_ne_iff_independent k _).mp
  intro he
  have hh := wedge_det d ![a,b,s]
  rw [he,map_zero,Matrix.det_fin_three] at hh
  simp [ha,hb] at hh
  exact hn hh.symm

omit [CharZero Ω] in
theorem square_fixes_delta (hx : RootLabels a b c x) (σ : Ω ≃ₐ[k] Ω)
    (hs : σ a = a ∧ σ b = b ∧ σ c = c) : (σ * σ) (delta x) = delta x := by
  obtain ⟨g,hg⟩ := perm_of_roots hx σ hs
  have he : σ (delta x) ^ 2 = delta x ^ 2 := by
    rw [map_delta_perm σ g hg,delta_sq,delta_sq,discriminant_invariant]
  change σ (σ (delta x)) = _
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h|h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

theorem cube_motion [IsAlgClosed Ω] (h : AlgebraicIndependent k ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg k Ω = 3) (hs : s^3 = c)
    {ζ : k} (hζ : ζ^3 = 1) :
    ∃ σ : Ω ≃ₐ[orientedBase k a b c x] Ω, σ s = (algebraMap k Ω ζ)^2 * s := by
  let z := algebraMap k Ω ζ
  have hz : (z * s)^3 = c := by rw [mul_pow,← map_pow,hζ,map_one,one_mul,hs]
  have hb : IsTranscendenceBasis k ![a,b,s] :=
    (cube_independent h hs).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [ht])
  have hb' : IsTranscendenceBasis k ![a,b,z*s] :=
    (cube_independent h hz).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [ht])
  obtain ⟨σ,hσ⟩ := extend_between_bases hb hb'
  have hu : σ s = z*s := hσ 2
  have hh : σ a = a ∧ σ b = b ∧ σ c = c :=
    ⟨hσ 0,hσ 1,by rw [← hs,map_pow,hu,hz,hs]⟩
  have hh' : (σ*σ) a = a ∧ (σ*σ) b = b ∧ (σ*σ) c = c := by
    simp [AlgEquiv.mul_apply,hh.1,hh.2.1,hh.2.2]
  refine ⟨AlgEquiv.ofRingEquiv (f := (σ*σ).toRingEquiv)
    (fix_oriented (σ*σ) hh' (square_fixes_delta hx σ hh)),?_⟩
  change σ (σ s) = z^2*s
  rw [hu,map_mul,hu,show σ z = z from σ.commutes ζ,sq,mul_assoc]

end Septic
