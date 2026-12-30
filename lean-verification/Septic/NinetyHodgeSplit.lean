import Septic.NinetyHodgeDimension
import Septic.NinetyHodgeSynthesis

/-! Записка 52. §4. Прямая сумма и точное описание обоих собственных подпространств. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

variable {f g x y : Tensor k}

theorem IsStar.add (hf : IsStar f g) (hx : IsStar x y) : IsStar (f+x) (g+y) := by
  intro a b c hab hbc
  rw [map_add,hf a b c hab hbc,hx a b c hab hbc]
  rfl

theorem IsStar.smul (hf : IsStar f g) (u : k) : IsStar (u • f) (u • g) := by
  intro a b c hab hbc
  rw [map_smul,hf a b c hab hbc]
  rfl

variable [CharZero k]

theorem sum_rank (hs : s^2 = -7) : finrank k ↥(side s ⊔ side (-s)) = 20 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (side s) (side (-s))
  rw [(disjoint hs).eq_bot,finrank_bot,add_zero,side_rank,side_rank] at he
  exact he

theorem split_cube (hs : s^2 = -7) : side s ⊔ side (-s) = cube k :=
  Submodule.eq_of_le_of_finrank_le (sup_le (side_le _) (side_le _))
    (by rw [sum_rank hs]; exact cube_upper)

theorem split_exists (hs : s^2 = -7) (h : f ∈ cube k) :
    ∃ x ∈ side s, ∃ y ∈ side (-s), x+y = f :=
  Submodule.mem_sup.mp (by rw [split_cube hs]; exact h)

theorem star_exists (hs : s^2 = -7) (h : f ∈ cube k) :
    ∃ g ∈ cube k, IsStar f g ∧ IsStar g ((-7 : k) • f) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := split_exists hs h
  have hx' := star_side hs hx
  have hy' := star_side (opposite hs) hy
  refine ⟨_,(cube k).add_mem ((cube k).smul_mem s (side_le _ hx))
    ((cube k).smul_mem (-s) (side_le _ hy)),hx'.add hy',?_⟩
  have he := (hx'.smul s).add (hy'.smul (-s))
  rwa [smul_smul,smul_smul,← sq,← sq,opposite hs,hs,← smul_add] at he

theorem side_iff (hs : s^2 = -7) (h : f ∈ cube k) :
    f ∈ side s ↔ IsStar f (s • f) := by
  refine ⟨star_side hs,fun he => ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := split_exists hs h
  have ht := (star_side hs hx).add (star_side (opposite hs) hy)
  have he' := he.unique ((cube k).smul_mem _ h)
    ((cube k).add_mem ((cube k).smul_mem _ (side_le _ hx))
      ((cube k).smul_mem _ (side_le _ hy))) ht
  rw [smul_add,add_right_inj] at he'
  have hz : (s - -s) • y = 0 := by rw [sub_smul,he',sub_self]
  rw [(smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (distinct hs)),add_zero]
  exact hx

end Hodge

end Septic.Ninety
