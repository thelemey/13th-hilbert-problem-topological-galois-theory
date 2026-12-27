import Septic.FiberPlaces

/-! Записка 45. Обе оценки для геометрического поля кривой.
Из геометрических предпосылок о дивизорах осталась только верхняя
оценка ветвления на семи слоях. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {y t : Label → M} {p q s : M} {g : ℕ} {S : Finset (Valuation M ℤᵐ⁰)}

def SevenBound (D : IntermediateField k M) (g : ℕ) : Prop :=
  ∀ (S : Finset (Valuation M ℤᵐ⁰)) (t : Label → M) (p : M),
    (∀ v ∈ S, CurvePlace D v) → Supported D S p →
    (∀ i, t i ∈ D) → Function.Injective t → (∀ i, t i-p ≠ 0) →
      SevenRamification S id t p g

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed (fiberBase k y)]

theorem curve_genus (r : Realizes k y) (hi : Function.Injective y)
    (h : CurveField (fiberBase k y) M)
    (hr : Algebra.trdeg k (fiberBase k y) < crossRank k y)
    (hg : SevenBound (fiberBase k y) g) :
    12 ≤ g ∧ (HasHamilton y → 15 ≤ g) := by
  obtain ⟨t,p,q,s,ht,H⟩ := branch_fiber r hi
  let D := fiberBase k y
  let C := crossField k (fun i => y i ^ 2)
  have he (i) : t i ∈ D := (algebraicClosure C M).algebraMap_mem (⟨t i,ht i⟩ : C)
  obtain ⟨S,hs⟩ := fiber_places h y t p q s
  have hp : 0 < mapDegree S id p + mapDegree S id q := by
    rcases H.some_nonconstant he hr with hn|hn
    · have hh := h.positive hs.valid hs.left hn
      omega
    · have hh := h.positive hs.valid hs.right hn
      omega
  have hh : FiberFamily D S id y t p q s g :=
    ⟨H,fun v hv a ha => (hs.valid v hv).2 ⟨a,ha⟩,he,hp,hs.sums,
      hg S t p hs.valid hs.left he H.inj H.left,hg S t q hs.valid hs.right he H.inj H.right⟩
  exact hh.genus hs.cover r hi

theorem rank_genus (r : Realizes k y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField (fiberBase k y) M).FG) (ht : Algebra.trdeg k M = 3)
    (hr : crossRank k y = 3) (hz : crossRank k (fun i => y i ^ 2) = 2)
    (hg : SevenBound (fiberBase k y) g) :
    12 ≤ g ∧ (HasHamilton y → 15 ≤ g) := by
  obtain ⟨hd,hc,_⟩ := fiber_base ht hz
  exact curve_genus r hi ⟨hf,hc⟩ (by rw [hr,hd];norm_num) hg

end Septic
