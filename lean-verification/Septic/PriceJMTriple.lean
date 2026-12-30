import Septic.PriceJMExchange
import Septic.PriceJMNeighbours

/-! Записка 58. §8. Соотношение кос запрещает повтор через одно место. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}

theorem Weight.triple [CharZero k] (hw : Weight s n c)
    (h : Chain s n) (hr : Realized s) (hi : i+2 < n) : c i ≠ c (i+2) := by
  intro he
  have hf : ¬ Weight s n (exchange c i) := by
    intro ht
    apply ht.neighbours h hr hi
    simp [exchange,he] <;> omega
  have hg : ¬ Weight s n (exchange c (i+1)) := by
    intro ht
    apply ht.neighbours h hr (show i+1 < n by omega)
    simp [exchange,he] <;> omega
  obtain ⟨v,hn,hv⟩ := hw
  have hu := hv.fixed h (show i+1 < n by omega) hf
  have ht := hv.fixed h hi hg
  have hs : s (i+1) v = -(s i v) := by
    rw [ht,hu,he,← neg_smul,neg_sub]
  have h₁ : s i (s i v) = v := by
    rw [← Module.End.mul_apply,h.sq i (by omega),Module.End.one_apply]
  have h₂ : s (i+1) (s i v) = -v := by
    rw [hu,map_smul,hs,smul_neg]
    have he' := congrArg (s i) hu
    rw [h₁,map_smul] at he'
    rw [← he']
  have hb := DFunLike.congr_fun (h.braid i hi) v
  simp only [Module.End.mul_apply] at hb
  rw [h₂,map_neg,hs,map_neg,h₁,map_neg,hs,neg_neg] at hb
  have hz : (2:k) • s i v = 0 := by rw [two_smul];exact neg_eq_iff_add_eq_zero.mp hb
  exact hn (h₁.symm.trans (by rw [(smul_eq_zero.mp hz).resolve_left (by norm_num),map_zero]))

end JM

end Septic.Price
