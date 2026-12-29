import Septic.NinetyLeading
import Septic.NinetyIntegral
import Septic.NinetyRatio

/-! Записка 52. Квадратичная сумма из поля одного корня имеет целый над ℤ старший квадратичный коэффициент. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {R : Finset (Label × Label)}

noncomputable def products {F : Type} [Field F] (R : Finset (Label × Label))
    (z : Label → F) : F := ∑ p ∈ R, z p.1 * z p.2

theorem products_value {u : Label → k} (h : ∀ i, Value w (z i) (u i)) :
    Value w (products R z) (products R u) :=
  vsum R fun p => vmul (h p.1) (h p.2)

theorem products_integral {A F : Type} [CommRing A] [Field F] [Algebra A F]
    {u : Label → F} (h : ∀ i, IsIntegral A (u i)) :
    IsIntegral A (products R u) :=
  IsIntegral.sum _ fun p _ => (h p.1).mul (h p.2)

theorem products_ratio [IsAlgClosed k] (h : CurveField k M) (hx : 1 < w.val x)
    (he : ∀ i, f (algebraMap k M l) (z i) = f (algebraMap k M l) x) :
    ∃ a : k, Value w (products R z / x^2) a ∧ IsIntegral ℤ a := by
  choose u hu hv using fun i => ratio_value h hx (he i)
  refine ⟨products R u,?_,products_integral fun i => ?_⟩
  · have hh : products R z / x^2 = products R (fun i => z i / x) := by
      simp only [products,div_eq_mul_inv,Finset.sum_mul]
      exact sum_congr rfl fun p _ => by rw [← inv_pow]; ring
    rw [hh]
    exact products_value hu
  · apply IsIntegral.of_pow (by decide : 0 < 7)
    rw [hv]
    exact isIntegral_one

theorem products_polynomial [CharZero M] [IsAlgClosed k] (h : CurveField k M)
    (hx : Transcendental k x)
    (he : ∀ i, f (algebraMap k M l) (z i) = f (algebraMap k M l) x)
    (hm : products R z ∈ k⟮x⟯) :
    ∃ P : k[X], aeval x P = products R z ∧ P.natDegree ≤ 2 ∧ IsIntegral ℤ (P.coeff 2) := by
  obtain ⟨P,hP⟩ := on_line hx (products_integral fun i => integral_root (he i)) hm
  obtain ⟨w,hw⟩ := have_pole h hx
  obtain ⟨a,ha,hi⟩ := products_ratio (R:=R) h hw he
  rw [← hP] at ha
  obtain ⟨hd,hc⟩ := quadratic_bound hw P ha
  exact ⟨P,hP,hd,hc.symm ▸ hi⟩

end Septic.Ninety
