import Septic.HasseGaussPlace
import Septic.HasseGaussField

/-! Записка 55. §6. Ограничение продолженного места в точности совпадает с исходным. Перенос констант и вычетов. -/
namespace Septic.HasseWitt
open IsLocalRing MvPolynomial
variable {K M ι : Type} [Field K] [Field M] [Algebra K M]
    {W : ValuationSubring K} {V : ValuationSubring M}
    {x : ι → M} {j : Resid W →+* Resid V}

variable (h : ExtendsPlace W V j)

include h

theorem ExtendsPlace.map {a : K} {b : Resid W} (ha : Reduces W a b) :
    Reduces V (algebraMap K M a) (j b) := by
  obtain ⟨a,rfl,rfl⟩ := ha
  exact h a

theorem ExtendsPlace.reflect {a : K} {b : Resid V}
    (ha : Reduces V (algebraMap K M a) b) : a ∈ W := by
  by_contra hn
  have hn' : a ≠ 0 := fun he => hn (he.symm ▸ W.zero_mem)
  let d : W := ⟨a⁻¹,(W.mem_or_inv_mem a).resolve_left hn⟩
  have hd : Reduces W a⁻¹ (residue W d) := ⟨d,rfl,rfl⟩
  have hz : residue W d = 0 := by
    by_contra hc
    have hh := hd.inv hc
    rw [inv_inv] at hh
    obtain ⟨y,hy,_⟩ := hh
    rw [← hy] at hn
    exact hn y.property
  have he := ha.mul (h.map hd)
  rw [← map_mul,mul_inv_cancel₀ hn',map_one,hz,map_zero,mul_zero] at he
  exact zero_ne_one (he.unique (Reduces.one V))

theorem ExtendsPlace.base : letI := j.toAlgebra; BaseResidue K (Resid W) V := by
  letI := j.toAlgebra
  intro a b hb
  let u : W := ⟨a,h.reflect hb⟩
  exact ⟨residue W u,(h u).unique hb⟩

theorem ExtendsPlace.lifts : letI := j.toAlgebra; BaseLifts K (Resid W) V := by
  letI := j.toAlgebra
  intro b
  obtain ⟨u,rfl⟩ := residue_surjective (R:=W) b
  exact ⟨u.val,h u⟩

end Septic.HasseWitt
