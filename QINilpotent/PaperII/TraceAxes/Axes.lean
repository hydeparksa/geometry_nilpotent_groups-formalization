module

public import QINilpotent.PaperII.PlaneAxes.Split

/-! The raising translates of the trace are kernel lines of the available tests. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace PlaneTest
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}

include h

theorem axis_trace (b : OrthonormalBasis I ℝ U) (m : y ∈ d.enlarged b x)
    (a : (d.tangentPlane x).orthogonalProjectionOnto y = 0) : y ∈ ℝ ∙ d.shell b x := by
  obtain ⟨z,k,t,rfl⟩ := (d.mem_enlarged b).mp m
  have v : (d.tangentPlane x).starProjection (z + t • d.shell b x) = 0 :=
    congrArg Subtype.val a
  have o : d.shell b x ∈ (d.tangentPlane x)ᗮ := fun _ q => d.trace_orth h q b
  rw [map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr k,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr o,smul_zero,add_zero] at v
  rw [v,zero_add]
  exact Submodule.mem_span_singleton.mpr ⟨t,rfl⟩

theorem trace_axis (b : OrthonormalBasis I ℝ U) (u : U) :
    exp ((d.lower u)†) (d.shell b x) ∈ axes M (d.tangentPlane x) (d.enlarged b x) := by
  let X := (d.lower u)†
  have p : X ∈ raising M D := mem_raising d.pos.1 (d.upper u)
  have f : exp X ∈ preserving (d.enlarged b x) := push_le.mp (d.positive_enlarged h b p).le
  have g : exp (-X) ∈ preserving (d.enlarged b x) :=
    push_le.mp (d.positive_enlarged h b ((raising M D).neg_mem p)).le
  refine ⟨f _ (d.enlarged_shell b x),_,d.closed.exp_principal ((alg M).neg_mem (d.upper u).1),?_⟩
  intro y m a
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp (d.axis_trace h b (g _ m) a)
  refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
  change t • exp X (d.shell b x) = y
  rw [← map_smul,e,← mul_apply_eq_comp,exp_undo,one_apply_eq_self]

end Data

end QINilpotent.PaperII.RankOne
