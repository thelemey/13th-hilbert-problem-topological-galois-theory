import Septic.CentralTrace

/-! Записка 49, §7. Снятие множителя следа.
Подъёмы фиксируют эндоморфизмы даже на уровне классов. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {P : Points (model p) M}

theorem scale_constant (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) (A B : Points (model p) M)
    {n : ℕ} (hn : n ≠ 0) (he : n • δ (model p) M A = n • δ (model p) M B) :
    δ (model p) M A = δ (model p) M B := by
  rw [← sub_eq_zero,← map_sub]
  apply (variations_zero hd hf _).mpr
  intro hm
  apply (variations_zero hd hf _).mp _ (model_multiple hd hf hp hp' hm hn)
  rw [map_nsmul,map_sub,smul_sub,he,sub_self]

theorem ModMap.centralizes (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728)
    {f : Points (model p) M →+ VariationSpace (model p) M} (h : ModMap f)
    (σ : M ≃+* M) (hσ : ∀ x : F, ∃ y : F, σ (algebraMap F M x) = algebraMap F M y)
    (e : Points (model p) M ≃+ Points (model p) M)
    (he : ∀ P, axis (e P) = (axis P).map σ)
    (ht : ∀ P, TwoPrimary P → e P = P)
    (hc : ∀ T, ¬ Moves F T → ¬ Moves F (e T))
    (hP : Moves F P) (hQ : Moves F (e P)) {Y : Points (model p) M}
    (hy : δ (model p) M Y = f P) : δ (model p) M (e Y) = f (e P) := by
  obtain ⟨ν,hν⟩ := point_conjugacy hd hP hQ
  obtain ⟨n,Z,hn,hz,hZ,hfix⟩ := h.trace hd hP
  have ha := central_trace hd hf hp hp' hP σ hσ e he ht ν hν (Z := Z) hfix (by
    intro μ hμ
    have hu := h.constant _ (hμ.constant hd hf hp hp')
    rw [map_sub,sub_eq_zero] at hu
    rw [hz,hu,hZ])
  have hb : ¬ Moves F (Z-n • Y) := by
    apply (variations_zero hd hf _).mp
    rw [map_sub,map_nsmul,hy,hZ,sub_self]
  have hu := (variations_zero hd hf _).mpr (hc _ hb)
  rw [map_sub,map_nsmul,map_sub,map_nsmul,sub_eq_zero] at hu
  have hv := (variations_zero hd hf _).mpr ha
  rw [map_sub,sub_eq_zero,hz,hu] at hv
  rw [← hν,← h.natural P _ hy]
  exact scale_constant hd hf hp hp' _ _ hn (by rw [h.natural P _ hy]; exact hv.symm)

end Septic.Deformation
