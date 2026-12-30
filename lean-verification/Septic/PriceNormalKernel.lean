import Septic.PriceImageComparison
import Septic.PriceSimpleSix

/-! Записка 58. §8. Малое ядро действия симметрической или знакопеременной группы тривиально. -/
namespace Septic.Price
open Equiv Equiv.Perm Finset
open scoped Classical
variable {G T A α : Type} [Group G] [Group T] [Group A] [Fintype α] [DecidableEq α] {m : ℕ}

theorem faithful_on_simple [Finite G] [IsSimpleGroup A] {ι : A →* G} (hi : Function.Injective ι)
    {ρ : G →* T} (h : Nat.card ρ.ker < Nat.card A) : Function.Injective (ρ.comp ι) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (ρ.comp ι).normal_ker.eq_bot_or_eq_top.resolve_right
  intro he
  let f (a : A) : ρ.ker := ⟨ι a,show a ∈ (ρ.comp ι).ker from he.symm ▸ Subgroup.mem_top a⟩
  exact h.not_ge (Nat.card_le_card_of_injective f (fun _ _ hh => hi (congrArg Subtype.val hh)))

theorem faithful_perm (hα : 3 ≤ Fintype.card α) {π : Perm α →* T}
    (hi : Function.Injective (π.comp (alternatingGroup α).subtype)) : Function.Injective π := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine eq_bot_iff.mpr ?_
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  have hm (t : Perm α) : g*t = t*g := by
    have hc : g*t*(t*g)⁻¹ ∈ alternatingGroup α := by
      rw [mem_alternatingGroup,map_mul,map_mul,map_inv,map_mul,mul_comm (sign g),mul_inv_cancel]
    have hh : (⟨g*t*(t*g)⁻¹,hc⟩ : alternatingGroup α) = 1 := by
      apply hi
      rw [map_one]
      change π (g*t*(t*g)⁻¹) = 1
      rw [map_mul,map_mul,map_inv,map_mul,he,one_mul,mul_one,mul_inv_cancel]
    exact mul_inv_eq_one.mp (congrArg Subtype.val hh)
  rw [Subgroup.mem_bot]
  apply Equiv.ext
  intro a
  change g a = a
  by_contra hn
  obtain ⟨b,hb⟩ : ∃ b : α, b ∉ ({a,g a} : Finset α) := by
    by_contra! h
    have hc := Finset.eq_univ_of_forall h
    have hp := Finset.card_pair (Ne.symm hn)
    rw [hc,card_univ] at hp
    omega
  simp only [mem_insert,mem_singleton,not_or] at hb
  have hu := congrArg (fun s : Perm α => s a) (hm (swap (g a) b))
  change (g * swap (g a) b) a = (swap (g a) b * g) a at hu
  rw [Perm.mul_apply,Perm.mul_apply,swap_apply_of_ne_of_ne (Ne.symm hn) (Ne.symm hb.1),
    swap_apply_left] at hu
  exact hb.2 hu.symm

theorem no_small_symmetric [Finite G] (e : G ≃* Perm α)
    (hα : 6 ≤ Fintype.card α) (h : m < Nat.card (alternatingGroup α)) : NoSmallKernel G m := by
  letI := simple_six_up hα
  intro T _ ρ hk
  let π := ρ.comp e.symm.toMonoidHom
  have hi : Function.Injective (π.comp (alternatingGroup α).subtype) :=
    faithful_on_simple (ρ:=ρ) (ι:=e.symm.toMonoidHom.comp (alternatingGroup α).subtype)
      (e.symm.injective.comp Subtype.val_injective) (hk.trans_lt h)
  have he := faithful_perm (by omega : 3 ≤ Fintype.card α) hi
  intro x y heq
  apply e.injective
  apply he
  change ρ (e.symm (e x)) = ρ (e.symm (e y))
  rwa [e.symm_apply_apply,e.symm_apply_apply]

theorem no_small_simple [Finite G] [IsSimpleGroup A] (e : G ≃* A)
    (h : m < Nat.card A) : NoSmallKernel G m := by
  intro T _ ρ hk
  have hi := faithful_on_simple (ρ:=ρ) (ι:=e.symm.toMonoidHom) e.symm.injective (hk.trans_lt h)
  intro x y heq
  apply e.injective
  apply hi
  change ρ (e.symm (e x)) = ρ (e.symm (e y))
  rwa [e.symm_apply_apply,e.symm_apply_apply]

end Septic.Price
