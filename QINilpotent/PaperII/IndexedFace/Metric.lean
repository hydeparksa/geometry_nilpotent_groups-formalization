module

public import QINilpotent.PaperII.IndexedFace.Cartan

/-! The natural lengths symmetrise every enlarged Cartan matrix on the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)

noncomputable def scale : Option ι → ℝ
  | none => factor (d.root d.first)
  | some i => factor (d.root i)

theorem scale_pos (a : Option ι) : 0 < d.scale a := by
  cases a
  · exact d.nonzero
  exact factor_pos (d.ne _)

theorem cost (i : ι) :
    factor (d.root d.first) * μ (coroot (d.root i)) = μ (sharp T (d.root i)) := by
  rw [evaluate (d.ne i) μ,mul_comm]
  by_cases a : d.root i ∈ active M D μ
  · rw [(d.labels i a).2]
  have z : μ (coroot (d.root i)) = 0 := by
    obtain ⟨n,t⟩ := d.mark (d.node i).1
    refine le_antisymm (not_lt.mp fun v => a ((d.active_iff (d.node i).1).mpr v)) ?_
    rw [t]
    positivity
  rw [z,zero_mul,zero_mul]

variable [DecidableEq ι]

theorem symmetric (i j : Option ι) :
    d.scale i * (d.matrix.entry i j : ℝ) = d.scale j * (d.matrix.entry j i : ℝ) := by
  cases i <;> cases j
  · rfl
  · rename_i j
    rw [scale,scale,first_row,first_column,mul_neg,d.cost,mul_neg,mul_comm (factor _),
      evaluate (d.ne j) μ]
  · rename_i i
    symm
    rw [scale,scale,first_row,first_column,mul_neg,d.cost,mul_neg,mul_comm (factor _),
      evaluate (d.ne i) μ]
  rename_i i j
  rw [scale,scale,old_entry,old_entry,mul_comm (factor _),← evaluate (d.ne i),
    mul_comm (factor _),← evaluate (d.ne j),sharp_symm]

noncomputable def symmetriser : Serre.Symmetriser d.matrix :=
  ⟨d.scale,d.scale_pos,d.symmetric⟩

end Listing

end QINilpotent.PaperII.Higher
