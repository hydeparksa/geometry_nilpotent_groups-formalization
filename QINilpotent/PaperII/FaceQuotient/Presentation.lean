module

public import QINilpotent.PaperII.FaceQuotient.Kernel

/-! Presentations of a two-step bracket with prescribed, intrinsic kernels. -/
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

noncomputable abbrev Part (A : Datum (Option ι)) (k : ℤ) := Serre.layer ℝ A none k

noncomputable def letter (A : Datum (Option ι)) : Part A 1 :=
  ⟨gen ℝ A none,layer_extra _ _ _⟩

noncomputable def nextLetter (i : ι) (u : Part A 1) : Part A 1 :=
  ⟨⁅gen ℝ A (some i),u.val⁆,layer_step ⟨some i,by simp⟩ u.property⟩

noncomputable def pairLetters (u v : Part A 1) : Part A 2 :=
  ⟨⁅u.val,v.val⁆,layer_lie u.property v.property⟩

structure Presentation (A : Datum (Option ι)) (a b : Option ι → ℤ)
    (x : U) (F : ι → Module.End ℝ U) (β : U →ₗ[ℝ] U →ₗ[ℝ] Z) where
  first : Part A 1 →ₗ[ℝ] U
  second : Part A 2 →ₗ[ℝ] Z
  top : first (letter A) = x
  lower : ∀ i w, first (nextLetter i w) = F i (first w)
  bracket : ∀ u v, second (pairLetters u v) = β (first u) (first v)
  first_onto : Function.Surjective first
  second_onto : Function.Surjective second
  first_kernel : ∀ u, first u = 0 ↔ u.val ∈ relations A a
  second_kernel : ∀ u, second u = 0 ↔ u.val ∈ relations A b

end QINilpotent.PaperII.Higher
