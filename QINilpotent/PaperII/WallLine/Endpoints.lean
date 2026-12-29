module

public import QINilpotent.PaperII.WallLine.RankOne

/-! Vanishing of the bracket of the two ends already implies
commutativity of the wall. Lowering words propagate the equation at
the bottom. Adjoint powers return the centraliser to the top. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {A B P Q : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
open Stratified

namespace Data
variable (d : Data (fullGroup H.horizontal) Y μ α)
include d

theorem central_bottom (m : x ∈ hSpace T μ) (k : x ≠ 0)
    (b : y ∈ hSpace T (mirror α μ)) (z : e.ad (i x) (i y) = 0) :
    y ∈ Path.centraliser e i (piece μ {α}) := by
  have t : piece μ {α} ≤ ((Envelope.tensor e i).flip y).ker := by
    refine d.minimal d.single ?_ ?_
    · rw [line_eq m k d.line,Submodule.span_singleton_le_iff_mem]
      exact z
    rintro _ rfl A a v hv
    have eq := Path.derivative a.1 (show e.ad (i v) (i y) = 0 from hv)
    rw [d.stops a b,map_zero,map_zero,add_zero] at eq
    exact eq
  exact (Submodule.mem_iInf _).mpr fun v => t v.property

theorem endpoints (m : x ∈ hSpace T μ) (k : x ≠ 0)
    (b : y ∈ hSpace T (mirror α μ)) (t : y ≠ 0) (z : e.ad (i x) (i y) = 0) :
    Path.Commutes e i (piece μ {α}) := by
  let C := Path.centraliser e i (piece μ {α})
  have sub : hSpace T (mirror α μ) ≤ C := by
    rw [line_eq b t d.bottom_line,Submodule.span_singleton_le_iff_mem]
    exact d.central_bottom m k b z
  obtain ⟨X,u⟩ := unit_exists d.node.1
  obtain ⟨n,h⟩ := d.mark d.node.1
  obtain ⟨w,j⟩ := d.last u h m k
  let v := ((X†)^n) ((X^n) x)
  have vc : v ∈ C := stays (Path.central_stable (d.raise u.1).1 (d.up u.1)) (sub w) n
  have vm : v ∈ hSpace T μ := by
    have e := power_shift (d.raise u.1) w n
    rwa [mirror,h,sub_add_cancel] at e
  have vn : v ≠ 0 := by
    intro eq
    apply j
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right,
      show (X^n)† = (X†)^n from star_pow X n,show ((X†)^n) ((X^n) x) = 0 from eq,inner_zero_right]
  have top : hSpace T μ ≤ C := by
    rw [line_eq vm vn d.line,Submodule.span_singleton_le_iff_mem]
    exact vc
  refine Path.from_top d.toGenerated d.single fun a ha w hw => ?_
  change e.ad (i a) (i w) = 0
  have eq : e.ad (i w) (i a) = 0 := (Submodule.mem_iInf _).mp (top ha) ⟨w,hw⟩
  rw [ExpChart.ad_skew H.smooth,eq,neg_zero]

end Data

end QINilpotent.PaperII.WallLine
