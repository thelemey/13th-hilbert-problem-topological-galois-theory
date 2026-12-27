import Septic.Simple
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! Для конструкции кривой достаточно факториальной оценки.
В действии на d смежных классах две из n-1 транспозиций
с общей меткой имеют одинаковый образ, если n > d! + 1. -/
namespace Septic.Curve
open Equiv Equiv.Perm Subgroup

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem large_kernel {G : Type} [Group G] [Finite G] (φ : Perm ι →* G)
    (h₇ : 7 ≤ Fintype.card ι) (h : Nat.card G + 1 < Fintype.card ι) :
    alternatingGroup ι ≤ φ.ker := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let f : {b : ι // b ≠ a} → G := fun b => φ (swap a b.val)
  have hn : ¬Function.Injective f := by
    intro hi
    have hc := Nat.card_le_card_of_injective f hi
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· = a),
      Fintype.card_subtype_eq] at hc
    omega
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨b,c,he,hne⟩ := hn
  have ht := isThreeCycle_swap_mul_swap_same (Ne.symm b.property) (Ne.symm c.property)
    (show b.val ≠ c.val from fun he => hne (Subtype.ext he))
  let ψ := φ.comp (alternatingGroup ι).subtype
  have hk : ψ.ker = ⊤ := by
    rw [eq_top_iff,← ht.alternating_normalClosure (by omega)]
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    apply MonoidHom.mem_ker.mpr
    change φ (swap a b.val * swap a c.val) = 1
    change φ (swap a b.val) = φ (swap a c.val) at he
    rw [map_mul,he,← map_mul,swap_mul_self,map_one]
  intro g hg
  exact (show (⟨g,hg⟩ : alternatingGroup ι) ∈ ψ.ker from hk.symm ▸ mem_top _)

theorem large_subgroup (H : Subgroup (Perm ι)) (h₇ : 7 ≤ Fintype.card ι)
    (hh : H.index.factorial + 1 < Fintype.card ι) : alternatingGroup ι ≤ H := by
  let G := Perm ι
  let φ := MulAction.toPermHom (Perm ι) (G ⧸ H)
  have h : Nat.card (Perm (G ⧸ H)) + 1 < Fintype.card ι := by
    rw [Nat.card_perm,← Subgroup.index_eq_card]
    exact hh
  intro g hg
  have he := MonoidHom.mem_ker.mp (large_kernel φ h₇ h hg)
  have ha : (↑(g * 1) : G ⧸ H) = ↑(1 : G) := DFunLike.congr_fun he (↑(1 : G) : G ⧸ H)
  rw [mul_one] at ha
  simpa using QuotientGroup.eq.mp ha.symm

theorem a7_embedding (H : Subgroup (Perm ι)) (h₇ : 7 ≤ Fintype.card ι)
    (hh : H.index.factorial + 1 < Fintype.card ι) :
    ∃ β : A7 →* H, Function.Injective β := by
  classical
  obtain ⟨e⟩ : Nonempty (Label ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using h₇)
  let f := (viaEmbeddingHom e).comp (alternatingGroup Label).subtype
  have hf (g : A7) : f g ∈ H := by
    apply large_subgroup H h₇ hh
    apply mem_alternatingGroup.mpr
    change sign (g.val.viaEmbedding e) = 1
    rw [viaEmbedding,sign_extendDomain]
    exact mem_alternatingGroup.mp g.property
  refine ⟨f.codRestrict H hf,?_⟩
  intro g h he
  exact Subtype.ext (viaEmbeddingHom_injective e (congrArg H.subtype he))

end Septic.Curve
