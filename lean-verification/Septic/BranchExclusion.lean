import Septic.TwoClusters
import Septic.ConjugateConfiguration

/-! Записка 44, §§5–6. Специализируем q в p, выбираем знаки и применяем
критерий двух карт. Не требуется переход к рядам Пюизё. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M] [IsAlgClosed M]
    {t : Label → F} {p q : M} {x y : Label → M}

theorem branch_exclusion (ht : Function.Injective t)
    (hp : Transcendental F p) (hq : Transcendental F⟮p⟯ q)
    (hy : ∀ i, y i^2 = moving p q (algebraMap F M (t i)))
    (h : ProjectivePair x y) (hx : Hamilton x) (hi : ∃ i, x i ≠ 0) : False := by
  letI : CharZero F := RingHom.charZero (algebraMap F M)
  have he : Transcendental F⟮p⟯ (q-p) := by
    intro ha
    have hu := ha.add (isAlgebraic_algebraMap (⟨p,mem_adjoin_simple_self F p⟩ : F⟮p⟯))
    change IsAlgebraic F⟮p⟯ (q-p+p) at hu
    exact hq (by rwa [sub_add_cancel] at hu)
  obtain ⟨V,u,v,hc,hu,hp',he',hh⟩ := moving_place ht hp he
  letI := hc
  have hq' := he'.add hp'
  rw [sub_add_cancel,zero_add] at hq'
  have hn (i) := ((hu i).sub hq').ne_zero (sub_ne_zero.mpr (hh.2.1 i))
  have hpq : p-q ≠ 0 := by
    intro hz
    exact he (by rw [← sub_eq_zero.mp hz,sub_self]; exact isAlgebraic_zero)
  obtain ⟨w,hw,hw'⟩ := residue_signs hu hp' hq' hh hy threeLabels
  obtain ⟨r,hr,hr',hr₀⟩ := conjugate_configuration ht hp hq hy hw h hx hi
  exact clusters_excluded hh hu hq' hw' hpq hn (fun i => (hw i).trans (hy i)) hr' hr₀ hr

end Septic
