import Septic.WildAmbient
import Septic.WildAdvance

/-! Записка 56. §4. Индукционный переход для любого элемента с подходящим вычетом и любой выбранной ветви. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω C M N : Type} [Field K] [Field Ω] [Field C] [Field M] [Field N]
    [Algebra K Ω] [Algebra C M] [Algebra C N]
    {j : M →+* Ω} {σ : A7 →* (M ≃ₐ[C] M)} {E : IntermediateField K Ω}
    {a b c y l : Ω} {x : Label → Ω} {S : Set Ω}
variable {p d : Ω}

variable (h : Ready E x l S p)
include h

theorem Ready.step (hp : p ∈ E) (hy : y^17-y = p) :
    extensionDegree E (enlarge E y) = 17 ∧ Ready (enlarge E y) x l S y := by
  obtain ⟨C,M,_,_,_,_,j,V,k,_,_,_,_,σ,τ,r,t,q,u,m,hE,hx,hr,ht,hl,rfl,hu,hs,hS⟩ := h
  obtain ⟨N,_,_,_,_,i,w,rfl,he,hw,hg⟩ := adjoin_in_ambient C hy
  exact advance m hE hx hr ht hl hu hs hS hp (i:=i) he hw hg

end Septic.Wild
