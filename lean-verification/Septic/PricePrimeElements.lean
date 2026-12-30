import Mathlib.GroupTheory.Sylow

/-! Записка 58. §6. Число элементов простого порядка при силовской подгруппе простого порядка. -/
namespace Septic.Price
open scoped Classical
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

theorem prime_generates {P : Subgroup G} (hp : Nat.card P = p) {s : P}
    (hs : s ≠ 1) : Subgroup.zpowers (s : G) = P := by
  have he := congrArg (Subgroup.map P.subtype) (zpowers_eq_top_of_prime_card hp hs)
  rw [← MonoidHom.range_eq_map,Subgroup.range_subtype,MonoidHom.map_zpowers] at he
  exact he

theorem many_prime_elements [Finite G] (hp : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    Nat.card (Sylow p G) * (p-1) ≤ Nat.card {x : G // orderOf x = p} := by
  let T (P : Sylow p G) := {x : (P : Subgroup G) // x ≠ 1}
  have ht (P : Sylow p G) : Nat.card (T P) = p-1 := by
    change Nat.card {x : (P : Subgroup G) // ¬ x = 1} = p-1
    letI := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun x : (P : Subgroup G) => x = 1),Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card,hp P]
  let e (P : Sylow p G) : Fin (p-1) ≃ T P := by
    letI := Fintype.ofFinite (T P)
    exact Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,ht P])
  let g (P : Sylow p G) (i : Fin (p-1)) := (e P i).val.val
  have hg (P : Sylow p G) (i : Fin (p-1)) : Subgroup.zpowers (g P i) = P :=
    prime_generates (hp P) (e P i).property
  let f : Sylow p G × Fin (p-1) → {x : G // orderOf x = p} :=
    fun ⟨P,i⟩ => ⟨g P i,by rw [← Nat.card_zpowers,hg,hp P]⟩
  have hi : Function.Injective f := by
    rintro ⟨P,i⟩ ⟨Q,j⟩ he
    have hh : g P i = g Q j := congrArg Subtype.val he
    have heq : P = Q := Sylow.ext (by rw [← hg P i,← hg Q j,hh])
    subst Q
    have hij := (e P).injective (show e P i = e P j from Subtype.ext (Subtype.ext hh))
    rw [hij]
  have hc := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_prod,Nat.card_fin] at hc

end Septic.Price
