import Mathlib.Order.Filter.Finite
import Septic.TorusUltraField
import Mathlib.Data.Fintype.EquivFin

/-! Записка 58. §4. Перенос верхней границы числа решений из ультрастепени. -/
namespace Septic.Price
open Torus Torus.Ultra Filter
open scoped Classical
variable {I J M : Type} [Field M] {U : Ultrafilter I}
    {m n r : ℕ} {x : I → Fin n → M} {t : I → Fin (m+1) → M}

theorem overflow {A B : Type} [Fintype B] (h : ¬ Nonempty (A ↪ B)) :
    Nonempty (Fin (Fintype.card B + 1) ↪ A) := by
  rcases finite_or_infinite A with ha|ha
  · letI := Fintype.ofFinite A
    rw [Function.Embedding.nonempty_iff_card_le] at h
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    omega
  exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding A)⟩

noncomputable def family (U : Ultrafilter I) (x : I → J → M) (j : J) : Ultra U M :=
  germHom U (fun i => x i j)

theorem family_eq [Finite J] (x y : I → J → M) :
    family U x = family U y ↔ ∀ᶠ i in (U : Filter I), x i = y i := by
  constructor
  · intro h
    have hh (j : J) : ∀ᶠ i in (U : Filter I), x i j = y i j := Germ.coe_eq.mp (congrFun h j)
    exact (eventually_all.mpr hh).mono (fun i hi => funext hi)
  intro h
  exact funext fun j => Germ.coe_eq.mpr (h.mono fun _ hi => congrFun hi j)

theorem eventual_bound [Finite J] {B : Type} [Fintype B]
    (P : I → (J → M) → Prop) (Q : (J → Ultra U M) → Prop)
    (hl : ∀ t : I → J → M, (∀ᶠ i in (U : Filter I), P i (t i)) → Q (family U t))
    (h : Nonempty (Subtype Q ↪ B)) :
    ∀ᶠ i in (U : Filter I), Nonempty (Subtype (P i) ↪ B) := by
  obtain ⟨e⟩ := h
  by_contra hn
  have hh := (U.em (fun i => Nonempty (Subtype (P i) ↪ B))).resolve_left hn
  let A := Fin (Fintype.card B + 1)
  have he (i : I) : ∃ f : A → J → M, ¬ Nonempty (Subtype (P i) ↪ B) →
      Function.Injective f ∧ ∀ a, P i (f a) := by
    by_cases h : Nonempty (Subtype (P i) ↪ B)
    · exact ⟨0,fun h' => (h' h).elim⟩
    obtain ⟨f⟩ := overflow h
    exact ⟨fun a => (f a).val,fun _ => ⟨Subtype.val_injective.comp f.injective,
      fun a => (f a).property⟩⟩
  choose f hf using he
  let g (a : A) : Subtype Q := ⟨family U (fun i => f i a),
    hl _ (hh.mono fun i hi => (hf i hi).2 a)⟩
  have hg : Function.Injective g := by
    intro a b hab
    have ha := (family_eq (U:=U) (fun i => f i a) (fun i => f i b)).mp
      (congrArg Subtype.val hab)
    obtain ⟨i,hi,he⟩ := (hh.and ha).exists
    exact (hf i hi).1 he
  have hc := Fintype.card_le_of_injective (e ∘ g) (e.injective.comp hg)
  rw [show Fintype.card A = Fintype.card B + 1 from Fintype.card_fin _] at hc
  omega

end Septic.Price
