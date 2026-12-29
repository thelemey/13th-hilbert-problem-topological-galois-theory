import Septic.NinetyForbidden
import Septic.NinetyMarkedSum
import Septic.NinetyPairOrbit

/-! Записка 52. На дополнении пары единичных меток её стабилизатор действует транзитивно. -/
namespace Septic.Ninety
open Finset Polynomial Equiv
open scoped Classical
variable {k : Type} [Field k] {l : k} {u : Label → k} {d a b i j r : Label}
    {H : Subgroup (Perm Label)} {T : Label → Finset (Label × Label)}

theorem reaches [CharZero k] (hl : Parameter l) (h : Layout l u d a b)
    {P : k[X]} (hd : P.natDegree ≤ 2) (hi : IsIntegral ℤ (P.coeff 2))
    (he : ∀ i, P.eval (u i) = products (marked H d a b i) u)
    (i : Label) (ha : i ≠ a) (hb : i ≠ b) : (a,b) ∈ marked H d a b i := by
  by_contra hn
  have hn' : i ≠ d := by
    rintro rfl
    exact hn (marked_iff.mpr ⟨1,H.one_mem,rfl,.inl ⟨rfl,rfl⟩⟩)
  apply forbidden hl hd hi
  · rw [← (h.special d).mpr rfl,he,marked_two h]
  · have hh := he i
    rw [h.other i hn' ha hb] at hh
    rw [hh]
    exact marked_integral h hl hn
  · have hh := he a
    rw [(h.unit a).mpr (.inl rfl)] at hh
    rw [hh]
    exact marked_integral h hl fun hp => (marked_distinct h.diff h.first h.second hp).1 rfl

variable {M : Type} [Field M] [Algebra k M] {s : M} {z : Label → M}
open scoped IntermediateField

theorem five [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois k⟮s⟯ M]
    (hl : Parameter l) (h : CurveField k M) (hs : Transcendental k s)
    (hp : sevenPolynomial z = poly (algebraMap k M l) s) (hi : Function.Injective z) :
    5 ∣ Nat.card (group k s z) := by
  obtain ⟨w,u,hu,he⟩ := special_fiber h hs hp
  obtain ⟨d,a,b,hb⟩ := layout hl he
  obtain ⟨P,hd,hc,hP⟩ := colors h hs hp hi (marked_stable (d:=d) (a:=a) (b:=b))
  apply pair_orbit hb.diff hb.first hb.second
  apply reaches hl hb hd hc
  intro i
  have hh := valued (hu i) P hd
  rw [hP] at hh
  exact unique hh (products_value hu)

end Septic.Ninety
