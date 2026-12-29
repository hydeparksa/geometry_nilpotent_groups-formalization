module

public import QINilpotent.PaperII.MarkPair.Connected
public import QINilpotent.PaperII.SerreForm.Comparison

/-! Indexing a marked face. All active simple roots have the same length and the same mark. -/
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

structure Listing (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) (ι : Type*) extends Generated M D μ where
  root : ι → T →ₗ[ℝ] ℝ
  node : ∀ j, root j ∈ nodes M D
  inj : Function.Injective root
  first : ι
  marked : root first ∈ active M D μ
  labels : ∀ j, root j ∈ active M D μ → μ (coroot (root j)) = 1 ∧ factor (root j) = factor (root first)

namespace Listing
variable (d : Listing M D μ ι)

theorem subset : Set.range d.root ⊆ nodes M D := by
  rintro _ ⟨j,rfl⟩
  exact d.node j

theorem ne (j : ι) : d.root j ≠ 0 := ne_of_positive (d.node j).1

theorem nonzero : 0 < factor (d.root d.first) := factor_pos (d.ne _)

noncomputable def face (d : Listing M D μ ι) := piece μ (Set.range d.root)

noncomputable def label (j : ι) := ⌊μ (coroot (d.root j))⌋₊

theorem label_eq (j : ι) : (d.label j : ℝ) = μ (coroot (d.root j)) := by
  obtain ⟨n,h⟩ := d.mark (d.node j).1
  rw [label,h,Nat.floor_natCast]

theorem binary (j : ι) : d.label j = 0 ∨ d.label j = 1 := by
  by_cases a : d.label j = 0
  · exact .inl a
  have b := d.label_eq j
  have m := (d.active_iff (d.node j).1).mpr (by rw [← b]; positivity)
  exact .inr (by exact_mod_cast b.trans (d.labels j m).1)

end Listing

end QINilpotent.PaperII.Higher
