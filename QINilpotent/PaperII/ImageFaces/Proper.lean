module

public import QINilpotent.PaperII.FourStrings.Exclude
public import QINilpotent.PaperII.SymplecticAction.Five
public import QINilpotent.PaperII.ShortTop.Line
public import QINilpotent.PaperII.ShortQuadratic.Theorem

/-! A face containing all horizontal vectors already contains every node. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {J₀ : Set (T →ₗ[ℝ] ℝ)}
variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem all_nodes (c : Chamber M Y) (j : J ⊆ nodes M Y) (a : piece μ J = ⊤) :
    nodes M Y = J := by
  obtain ⟨Z,d⟩ := outside c j
  have s (v : V) : Z.val v = μ Z • v := by
    have m : v ∈ piece μ J := by rw [a]; trivial
    refine face_induction (motive := fun w => Z.val w = μ Z • w) m ?_ (by simp) ?_
    · intro ν b y h
      have e := loss_vanish d.vanish b.2
      rw [LinearMap.sub_apply] at e
      rw [mem_hSpace.mp h Z,sub_eq_zero.mp e]
    intro x y h k
    rw [map_add,h,k,smul_add]
  refine Subset.antisymm ?_ j
  intro γ k
  by_contra n
  obtain ⟨X,h,b⟩ := mem_adjointWeights.mp k.1.2
  have m := h.2 Z
  rw [LinearMap.neg_apply,d.unit γ k n,neg_one_smul] at m
  apply b
  apply ContinuousLinearMap.ext
  intro v
  have t : Z.val (X v) - X (Z.val v) = -X v := DFunLike.congr_fun m v
  rw [s,s,map_smul,sub_self] at t
  exact neg_eq_zero.mp t.symm

def properFaces (e : ExpChart G L) (i : V →ₗ[ℝ] L) (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T)
    (μ : T →ₗ[ℝ] ℝ) (x : V) : Prop :=
  ∀ J ⊆ nodes M Y, (∃ α ∈ J, α ∈ active M Y μ) → piece μ J ≠ ⊤ →
    Path.Commutes e i (piece μ J) ∧ (FaceOrbit.Wide M Y μ J → ∀ ξ, Wall.Full J ξ →
      Wall.Reached M μ ξ x)

end QINilpotent.PaperII.Images
