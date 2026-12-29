import Septic.WildEnlarged
import Septic.HasseDescendTest

/-! Записка 56. §6. Спуск критерия для одного корня из эквивариантного расширения. -/
namespace Septic.Wild
open IntermediateField HasseWitt Frobenius
open scoped Classical IntermediateField
variable {E L R M : Type} [Field E] [Field L] [Field R] [Field M]
    [Algebra E L] [Algebra R M] {π : A7 ≃* (L ≃ₐ[E] L)}
    {σ : A7 ≃* (M ≃ₐ[R] M)} {ι : L →+* M} {x : Label → L} {r : E}

theorem Enlarged.test [IsGalois E L] (h : Enlarged π r)
    (hx : PermutesSeven π x) (hi : Function.Injective x) :
    OneRootTest E x (algebraMap E L ((3+2*r)/9)) := by
  obtain ⟨R,M,_,_,_,_,σ,ι,V,k,_,_,_,_,τ,he,hr,m,_⟩ := h
  obtain ⟨s,hs⟩ := he.fixed r
  let l := (3+2*s)/9
  have hl : algebraMap R M l = ι (algebraMap E L ((3+2*r)/9)) := by
    simp only [l,map_div₀,map_add,map_mul,map_ofNat,hs]
  have hp : PermutesSeven σ (ι ∘ x) := by
    intro g i
    rw [Function.comp_apply,he g,hx g,Function.comp_apply]
  have hv : Reduces V (algebraMap R M l) 14 := by
    rw [hl]
    simpa only [map_div₀,map_add,map_mul,map_ofNat] using lambda_reduces hr
  rintro i w hw ⟨u,hu⟩
  obtain ⟨d,hd⟩ := he.fixed u
  rw [hu,Ninety.map_f,← hl] at hd
  apply he.reflect
  exact one_field (l:=l) (s:=d) (V:=V) (τ:=τ) σ hp (ι.injective.comp hi)
    (i:=i) (he.one_root hw) hd.symm m.compatible hv m.curve m.vanishes

end Septic.Wild
