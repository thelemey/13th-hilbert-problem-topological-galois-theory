import Septic.CurveIndexResidueLine
import Septic.CurveIndexResidueTransport
import Septic.CurveIndexResidueSubstitute

/-! Записка 04. §2, лемма 3. Достаточный критерий на двух формальных преобразованиях корней. -/
namespace Septic.CurveIndex
open PowerSeries
open scoped Classical
variable {k E F L : Type} [Field k] [Field E] [Field F] [Field L] [Algebra k E] [Algebra k F]
    [Algebra F⟦X⟧ L] [IsFractionRing F⟦X⟧ L]
    {j : E →+* L} {s : E ≃ₐ[k] E} {β : F ≃ₐ[k] F}
variable {I : Type} {x : I → E} {w : I → F⟦X⟧} {π : I → I}
    {φ : F⟦X⟧ →+* F⟦X⟧}
open scoped TensorProduct
variable {G V : Type} [Group G] [AddCommGroup V] [Module k V] {A : G → V ≃ₗ[k] V}
    {σ : G →* (E ≃ₐ[k] E)} {u : G → E} {c : G → G → kˣ} {z : E ⊗[k] V}
    {g h : G} {t r : F} {τ : I → I}

theorem actSeries_over
    (hj : ∀ a : k, j (algebraMap k E a) = algebraMap F⟦X⟧ L (C (algebraMap k F a)))
    (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hw : ∀ i, j (x i) = algebraMap F⟦X⟧ L (w i))
    (hs : ∀ i, s (x i) = x (π i))
    (ht : t ≠ 0) (he : ∀ i, actSeries t β (w i) = w (π i)) :
    (seriesPlace j hj).over s β :=
  seriesPlace_over hj hx hw hs (actSeries_injective ht β)
    (fun a => by rw [actSeries_C,β.commutes]) he (actSeries_residue t β)

theorem HasMultiplier.series_test [Finite G] [IsAlgClosed k]
    (ha : HasMultiplier A c) (hz : z ≠ 0) (hu : ∀ a, tensorAction σ A a z = u a • z)
    (hj : ∀ a : k, j (algebraMap k E a) = algebraMap F⟦X⟧ L (C (algebraMap k F a)))
    (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hw : ∀ i, j (x i) = algebraMap F⟦X⟧ L (w i))
    (hg : ∀ i, σ g (x i) = x (π i)) (hh : ∀ i, σ h (x i) = x (τ i))
    (ht : t ≠ 0) (hr : r ≠ 0)
    (he : ∀ i, actSeries t (1 : F ≃ₐ[k] F) (w i) = w (π i))
    (hf : ∀ i, actSeries r β (w i) = w (τ i)) (hc : Commute g h) :
    Commute (A g) (A h) :=
  ha.commutes_over hz hu (actSeries_over hj hx hw hg ht he) (actSeries_over hj hx hw hh hr hf) hc

end Septic.CurveIndex
