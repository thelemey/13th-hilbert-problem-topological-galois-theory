import Septic.CurveIndexPencilLocalOrder
import Septic.NinetyPeriods

/-! Записка 04. §4. Циклы инерции на метках в конечном слое пучка. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] [IsGalois k⟮s⟯ M]

theorem pencil_cycle (hj : 0 < j) (hl : j < 7)
    (h : CurveField k M) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z)
    (hs : Value w s a) (hu : ∀ i, Value w (z i) (u i))
    (he : sevenPolynomial u = pencil j a) (i : Label) :
    CycleBound k⟮s⟯ w (z i) ((pencil j a).rootMultiplicity (u i)) := by
  let c := algebraMap k M (u i)
  have hn : z i - c ≠ 0 := sub_ne_zero.mpr fun hh =>
    (pencil_at hz i).transcendental hj ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) (u i))
  refine ⟨z i-c,hn,(order_pos _ hn).mpr (value_iff.mp (hu i)),?_,?_,?_⟩
  · rw [← finite_index h ht hs]
    exact (pencil_at hz i).local_order hj hl ht (hu i) hs
  · intro σ hσ
    have hc : σ c = c := σ.commutes (⟨c,k⟮s⟯.algebraMap_mem (u i)⟩ : k⟮s⟯)
    rwa [map_sub,hc,sub_left_inj] at hσ
  let T := univ.filter fun q => u q = u i
  refine ⟨T.image fun q => z q - c,?_,?_⟩
  · apply card_image_le.trans
    unfold T
    rw [fiber_card,he]
  intro g
  obtain ⟨p,_,hp⟩ := pencil_permute hz hi g.val
  have hc : g.val c = c := g.val.commutes (⟨c,k⟮s⟯.algebraMap_mem (u i)⟩ : k⟮s⟯)
  have hh := same_value g (hu i)
  rw [hp] at hh
  exact mem_image.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,Ninety.unique (hu _) hh⟩,
    by rw [map_sub,hp,hc]⟩

omit [IsGalois k⟮s⟯ M] [CharZero M] in
theorem label_index {n : Label → ℕ} {r : ℕ}
    (h : CurveField k M) (ht : Transcendental k s)
    (hg : adjoin k⟮s⟯ (Set.range z) = ⊤)
    (hc : ∀ i, CycleBound k⟮s⟯ w (z i) (n i))
    (hm : ∀ i, n i ∣ r) (ha : r ∣ Nat.card (inertia k⟮s⟯ w)) :
    Nat.card (inertia k⟮s⟯ w) = r := by
  haveI := finite_parameter h.fg h.trdeg ht
  obtain ⟨g,hg'⟩ := generator (D:=k⟮s⟯) (w:=w) h
  have he : g.val^r = 1 := label_ext hg fun i => (hc i).fixes h g hg' (hm i)
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [Subgroup.orderOf_coe,hg'] at hd
  exact Nat.dvd_antisymm hd ha

end Septic.CurveIndex
