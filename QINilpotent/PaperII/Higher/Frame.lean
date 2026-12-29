module

public import QINilpotent.PaperII.Binary.Conclusion

/-! The split highest line and a diagram with at least two nodes. -/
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

structure Frame (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) (x : V)
    : Prop extends Summit M D μ x where
  maximum : TopWeight D μ
  sep : Separates D (hWeights T)
  split : DerivedSplit.Split toSummit.toGenerated
  plural : (nodes M D).Nontrivial

theorem summit_exists (g : Generated M D μ) (k : finrank ℝ (hSpace T μ) = 1) :
    ∃ x, Summit M D μ x := by
  obtain ⟨x,m,n⟩ := mem_weights.mp g.highest.occurs
  exact ⟨‖x‖⁻¹ • x,g,k,Submodule.smul_mem _ _ m,norm_smul_inv_norm n⟩

namespace Frame
variable (f : Frame M D μ x)
include f

theorem lines (a : α ∈ nodes M D) : multiplicity M α = 1 := f.split.lines α a

theorem reduced (a : α ∈ nodes M D) : Strings.Reduced M α :=
  line_reduced f.toChamber a.1 (f.lines a)

theorem proper (a : α ∈ nodes M D) : piece μ {α} ≠ ⊤ := by
  intro p
  obtain ⟨β,b,γ,c,n⟩ := f.plural
  exact n ((unique_node f.toChamber a p b).trans (unique_node f.toChamber a p c).symm)

theorem marked : ∃ α ∈ nodes M D, α ∈ active M D μ :=
  f.component Subset.rfl f.plural.nonempty (fun _ _ _ a _ => a)

theorem wall (a : α ∈ nodes M D) (m : α ∈ active M D μ) : WallLine.Data M D μ α :=
  ⟨f.toGenerated,f.line,a,m,f.reduced a⟩

end Frame

end QINilpotent.PaperII.Higher
