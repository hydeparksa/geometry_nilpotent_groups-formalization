module

public import QINilpotent.PaperII.FaceQuotient.Presentation

/-! The marked horizontal module and bracket depend only on the augmented diagram and the two indicated multidegrees. -/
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
variable (p : Presentation A a b x F β) (q : Presentation A a b x' F' γ)
include p q

omit p q [DecidableEq ι] in
theorem equivalent {D : Type*} [AddCommGroup D] [Module ℝ D]
    (f : D →ₗ[ℝ] Z) (g : D →ₗ[ℝ] Z') (h : Function.Surjective f) (k : Function.Surjective g)
    (w : ∀ u, f u = 0 ↔ g u = 0) : ∃ e : Z ≃ₗ[ℝ] Z', ∀ u, e (f u) = g u := by
  have t : LinearMap.ker f = LinearMap.ker g := by
    ext x; exact w x
  refine ⟨(f.quotKerEquivOfSurjective h).symm.trans
    ((Submodule.quotEquivOfEq _ _ t).trans (g.quotKerEquivOfSurjective k)),fun u => ?_⟩
  rw [LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem compare :
    ∃ (e : U ≃ₗ[ℝ] U') (l : Z ≃ₗ[ℝ] Z'), e x = x' ∧
      (∀ i u, e (F i u) = F' i (e u)) ∧ ∀ u v, l (β u v) = γ (e u) (e v) := by
  obtain ⟨e,m⟩ := equivalent p.first q.first p.first_onto q.first_onto
    (fun u => (p.first_kernel u).trans (q.first_kernel u).symm)
  obtain ⟨l,n⟩ := equivalent p.second q.second p.second_onto q.second_onto
    (fun u => (p.second_kernel u).trans (q.second_kernel u).symm)
  refine ⟨e,l,by rw [← p.top,m,q.top],?_,?_⟩
  · intro i u
    obtain ⟨z,rfl⟩ := p.first_onto u
    rw [← p.lower,m,q.lower,m]
  intro u v
  obtain ⟨z,rfl⟩ := p.first_onto u
  obtain ⟨w,rfl⟩ := p.first_onto v
  rw [← p.bracket,n,q.bracket,m,m]

end Presentation

end QINilpotent.PaperII.Higher
