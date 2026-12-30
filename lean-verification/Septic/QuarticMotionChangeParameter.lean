import Septic.QuarticMotionUniform

/-! Записка 62. §8. Замена униформизатора при ненулевом вычете отношения. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

variable {F : IntermediateField K M} {t : Resid V}

theorem reduce_zpow (hx : Reduces V x t) (ht : t ≠ 0) (n : ℤ) :
    Reduces V (x^n) (t^n) := by
  cases n with
  | ofNat n =>
    change Reduces V (x^(n:ℤ)) (t^(n:ℤ))
    rw [zpow_natCast,zpow_natCast]
    exact hx.pow n
  | negSucc n =>
    rw [zpow_negSucc,zpow_negSucc]
    exact (hx.pow _).inv (pow_ne_zero _ ht)

theorem Uniform.replace (H : Uniform ρ h F) (hy : y ∈ F)
    (hu : Reduces V (y/h) t) (ht : t ≠ 0) : Uniform ρ y F := by
  have hh : y = h * (y/h) := (mul_div_cancel₀ _ H.nonzero).symm
  have hn := hu.ne_zero ht
  have hy' : y ≠ 0 := by rw [hh];exact mul_ne_zero H.nonzero hn
  have hc : Reduces V y 0 := by
    have hc := H.centered.mul hu
    rwa [← hh,zero_mul] at hc
  refine ⟨hy,hy',hc,H.base,?_⟩
  have hm : t ∈ Set.range ρ := H.residues ▸
    (show t ∈ {s | ∃ x ∈ F, Reduces V x s} from ⟨_,div_mem hy H.mem,hu⟩)
  obtain ⟨a,rfl⟩ := hm
  have ha := (map_ne_zero_iff ρ ρ.injective).mp ht
  intro z hz hn'
  obtain ⟨n,b,hb,u,hr,rfl⟩ := H.expansion z hz hn'
  refine ⟨n,b/a^n,div_ne_zero hb (zpow_ne_zero _ ha),u/(y/h)^n,?_,?_⟩
  · rw [map_div₀,map_zpow₀]
    exact hr.div (reduce_zpow hu ht n) (zpow_ne_zero _ ht)
  have he : y^n = h^n*(y/h)^n := by rw [← mul_zpow,← hh]
  rw [he,mul_assoc,mul_div_cancel₀ _ (zpow_ne_zero _ hn)]

end Septic.QuarticMotion
