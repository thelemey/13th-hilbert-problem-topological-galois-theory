import Septic.CurveIndexMultiplierPrimitive

/-! Записка 04. §2, лемма 3. Скаляр, переводящий один примитивный набор в другой, обратим в основном кольце. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical nonZeroDivisors
variable {R E I : Type} [CommRing R] [IsDomain R] [Field E] [Algebra R E]
    [IsFractionRing R E] [Fintype I] {x y : I → R}

theorem PrimitiveValues.gcd [NormalizedGCDMonoid R] (hx : PrimitiveValues x) : univ.gcd x = 1 := by
  rw [← Finset.normalize_gcd,normalize_eq_one]
  exact hx _ (fun i => Finset.gcd_dvd (mem_univ i))

theorem PrimitiveValues.ratio [NormalizedGCDMonoid R] (hx : PrimitiveValues x)
    (hy : PrimitiveValues y) {t : E}
    (h : ∀ i, t * algebraMap R E (x i) = algebraMap R E (y i)) :
    ∃ r : Rˣ, t = algebraMap R E (r : R) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=R) t
  have hn := map_ne_zero_of_mem_nonZeroDivisors (algebraMap R E) (IsFractionRing.injective R E) hb
  have he (i) : a * x i = b * y i := by
    apply IsFractionRing.injective R E
    rw [map_mul,map_mul,mul_comm (algebraMap R E b)]
    exact (div_eq_iff hn).mp (by rw [← div_mul_eq_mul_div,h])
  have hg : normalize a = normalize b := by
    have hu := Finset.gcd_congr (s₁:=univ) (s₂:=univ) (f:=fun i => a*x i)
      (g:=fun i => b*y i) rfl (fun i _ => he i)
    rwa [Finset.gcd_mul_left,Finset.gcd_mul_left,hx.gcd,hy.gcd,mul_one,mul_one] at hu
  obtain ⟨r,hr⟩ := normalize_eq_normalize_iff_associated.mp hg.symm
  exact ⟨r,by rw [← hr,map_mul,mul_div_cancel_left₀ _ hn]⟩

end Septic.CurveIndex
