import Septic.ZeroRank
import Septic.SepticDescent

/-! Записка 51. Теорема 1 для общей септики на произвольной полной ступени. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}
open Descent Quarter
variable {B : Frame M}
open scoped IntermediateField
variable {K E : IntermediateField k M}

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M]
    {L : IntermediateField K M} {T : IntermediateField E M}

def RankAt (T : IntermediateField E M) [IsGalois E T]
    (X : Label → T) : Prop :=
  ∀ (i : Label) (σ : Label ↪ (E⟮X i⟯ →ₐ[E] T)), slots σ (rootAt E (X i)) = X →
    ∀ (z h : E⟮X i⟯), z ≠ 0 → Function.Injective (slots σ z) →
    crossRank k (slots σ z) = 3 → h ∈ elementU k E z → h ≠ 0 →
    7*(h^2/z)-algebraMap E E⟮X i⟯ (Algebra.trace E E⟮X i⟯ (h^2/z)) = 0 →
    ∀ (H : Frame E) (δ : E) (Y : Label → T), H.On X Y → δ ≠ 1 →
    (∀ j, (1-algebraMap E T δ*squared Y j)*slots σ z j = 1-squared Y j) →
    let B := ambientFrame H
    let D := crossField k (T.val ∘ slots σ h)
    Ranks (parameterField k B δ.val) D

set_option maxHeartbeats 850000 in
theorem septic_zero_rank (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k M = 3) (E : IntermediateField k M) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    K ≤ E → E ⊓ L.restrictScalars k = K →
    ∃ hg : IsGalois E (stageField L E),
      letI := hg
      RankAt (stageField L E) (stageValue L E ∘ labelIn K x) := by
  intro K L hk hm
  let U := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  letI := stage_galois L hk
  obtain ⟨π,hπ⟩ := stage_action ρ U hρ hk hm
  have he : Algebra.trdeg k E = 3 := le_antisymm
    ((trdeg_le_of_injective E.val E.val.injective).trans ht.le)
    ((oriented_trdeg hi ht x).ge.trans (trdeg_le_of_injective (inclusion hk) (inclusion hk).injective))
  refine ⟨inferInstance,?_⟩
  intro i σ hs z h hz hj hr hh hn hI H δ Y ho hd hy
  have hx' : Function.Injective (stageValue L E ∘ U) := fun _ _ he' =>
    hx.inj (congrArg (stageField L E).val he')
  have hd' : algebraMap E (stageField L E) δ ≠ 1 := by
    rw [← map_one (algebraMap E _)]
    exact (algebraMap E (stageField L E)).injective.ne hd
  obtain ⟨r,hc,hu,hv⟩ := trace_right π hπ hx' he σ hs hz hj hr hh hn hI hd' hy
  obtain ⟨hw,hw',_⟩ := ambient_right hc hu hv
  exact zero_rank (B:=ambientFrame H) ht hx (septic_crossRank hi hx ht) (ambient_on ho) hw hw'

end Septic.Parameters
