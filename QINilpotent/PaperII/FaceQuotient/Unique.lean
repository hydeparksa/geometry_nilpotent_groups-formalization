module

public import QINilpotent.PaperII.FaceQuotient.Compare

/-! When the highest vector and simple lowerings are fixed, only the identification of the second layer remains. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {ι U U' Z Z' : Type*} [DecidableEq ι] {A : Serre.Datum (Option ι)}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Z'] [Module ℝ Z']
    {a b : Option ι → ℤ}
    {x : U} {x' : U'} {F : ι → Module.End ℝ U} {F' : ι → Module.End ℝ U'}
    {β : U →ₗ[ℝ] U →ₗ[ℝ] Z} {γ : U' →ₗ[ℝ] U' →ₗ[ℝ] Z'}

open Serre

namespace Presentation
variable (p : Presentation A a b x F β)
include p

theorem fixes (e : U ≃ₗ[ℝ] U) (t : e x = x)
    (k : ∀ i u, e (F i u) = F i (e u)) (w : U) : e w = w := by
  obtain ⟨z,rfl⟩ := p.first_onto w
  let P (j : ℤ) (u : Positive ℝ A) := j = 1 →
    ∃ h : u ∈ Part A 1, e (p.first ⟨u,h⟩) = p.first ⟨u,h⟩
  have v : P 1 z.val := by
    refine layer_induction P ?_ ?_ ?_ ?_ ?_ ?_ one_pos z.property
    · exact fun _ => ⟨(letter A).property,by
        change e (p.first (letter A)) = p.first (letter A)
        rw [p.top,t]⟩
    · exact fun _ _ => ⟨Submodule.zero_mem _,by
        change e (p.first 0) = p.first 0
        rw [map_zero,map_zero]⟩
    · intro a u v h g d
      obtain ⟨m,r⟩ := h d
      obtain ⟨n,l⟩ := g d
      refine ⟨Submodule.add_mem _ m n,?_⟩
      change e (p.first (⟨u,m⟩ + ⟨v,n⟩)) = p.first (⟨u,m⟩ + ⟨v,n⟩)
      rw [map_add,map_add,r,l]
    · intro a t u h d
      obtain ⟨m,r⟩ := h d
      refine ⟨Submodule.smul_mem _ t m,?_⟩
      change e (p.first (t • ⟨u,m⟩)) = p.first (t • ⟨u,m⟩)
      rw [map_smul,map_smul,r]
    · rintro a _ ⟨_|i,n⟩ u _ b d
      · exact (n rfl).elim
      obtain ⟨m,r⟩ := b d
      refine ⟨(nextLetter i (A := A) ⟨u,m⟩).property,?_⟩
      change e (p.first (nextLetter i ⟨u,m⟩)) = p.first (nextLetter i ⟨u,m⟩)
      rw [p.lower,k,r]
    intro a b r l u _ v _ _ _ d
    omega
  exact (v rfl).choose_spec

theorem unique {γ : U →ₗ[ℝ] U →ₗ[ℝ] Z'} (q : Presentation A a b x F γ) :
    ∃ e : Z ≃ₗ[ℝ] Z', ∀ u v, e (β u v) = γ u v := by
  obtain ⟨f,e,m,k,n⟩ := p.compare q
  exact ⟨e,fun u v => by rw [n,p.fixes f m k,p.fixes f m k]⟩

end Presentation

end QINilpotent.PaperII.Higher
