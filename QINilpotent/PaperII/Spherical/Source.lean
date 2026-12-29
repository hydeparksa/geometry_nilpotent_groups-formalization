module

public import QINilpotent.PaperII.Spherical.Ends

/-! All simple lowerings as letters. Their triple commutators are again letters. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

namespace Context
variable (d : Context M Y μ α x)
include d in

theorem index_mem (i j k : rootSpace M T (-α)) :
    br (br (i.val†) j.val) k.val ∈ rootSpace M T (-α) := by
  have b := d.torus.adj_root d.closed d.polar i.property
  simpa only [neg_neg,add_neg_cancel,zero_add] using
    root_bracket d.closed (root_bracket d.closed b j.property) k.property

noncomputable def rules : Rules (rootSpace M T (-α)) where
  mark i j := dot α i.val j.val * μ (coroot α)
  scale _ _ _ := 1
  index i j k := ⟨_,d.index_mem i j k⟩

noncomputable def source : Source M Y μ x d.rules where
  toSummit := d.toSummit
  F i := i.val
  simple i := ⟨α,d.node,i.property⟩
  cover β b := by
    rw [d.single,Set.mem_singleton_iff] at b
    subst β
    exact fun X m => Submodule.subset_span ⟨⟨X,m⟩,rfl⟩
  weight i j := d.mark_line i.property j.property d.line d.top
  relation i j k := (one_smul ℝ _).symm

end Context

end QINilpotent.PaperII.Spherical
