module

public import QINilpotent.PaperII.ShortAxis.Top
public import QINilpotent.PaperII.Wall.Witness

/-! At height four the compression vanishes at negative weights. On positive lowering words it is the same scalar multiple of the coroot at both available levels. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule

namespace Context
variable (d : Context M Y μ α x)
include d
variable (q : μ (coroot α) = 4) {k : ℝ} (t : moment M x x = k • (coroot α).val)
include q

theorem compression_negative (b : (coroot α).val v = s • v) (l : s < 0) :
    compression M x v = 0 := by
  have n : br (coroot α).val (moment M v x) = (s-4) • moment M v x := by
    rw [moment_bracket d.closed d.polar d.derived_coroot,d.torus.sym (coroot α).property,
      b,mem_hSpace.mp d.top,q,map_smul,LinearMap.smul_apply,map_smul,sub_smul]
  have z := d.outside_range ((closed_alg d.closed).ideal.le (moment_mem M v x)) n
    (by rw [abs_of_neg (by linarith : s-4 < 0)]; linarith)
  rw [compression_apply,z,zero_apply]

include t

theorem compression_first (a : X ∈ rootSpace M T (-α)) :
    compression M x (X x) = k • (coroot α).val (X x) := by
  have e := moment_bracket d.closed d.polar (d.low a) x x
  rw [t,map_smul,br_skew,lower_relation d.ne a,Wall.raise_zero d.toChamber d.highest d.pos.1 a d.top,
    map_zero,sub_zero] at e
  rw [compression_apply,← e,apply_br (lower_relation d.ne a),mem_hSpace.mp d.top,q,
    map_smul,smul_apply,neg_apply,smul_apply]
  module

theorem compression_word (h : Word M μ (nodes M Y) ν v) :
    ν (coroot α) ≤ 4 ∧ (2 < ν (coroot α) → v ∈ hSpace T μ) ∧
    (0 < ν (coroot α) → compression M x v = k • (coroot α).val v) := by
  induction h with
  | start m =>
    refine ⟨q.le,fun _ => m,fun _ => ?_⟩
    obtain ⟨r,rfl⟩ := d.scalar m
    rw [map_smul,map_smul,compression_apply,t,smul_apply,smul_comm]
  | @lower ν v γ X _ a b ih =>
    rw [d.single,Set.mem_singleton_iff] at a
    subst γ
    rw [LinearMap.sub_apply,coroot_value d.ne]
    obtain ⟨l,m,_⟩ := ih
    refine ⟨by linarith,by intro; exfalso; linarith,fun g => ?_⟩
    obtain ⟨r,rfl⟩ := d.scalar (m (by linarith))
    rw [map_smul,map_smul,map_smul,d.compression_first q t b,smul_comm]

end Context

end QINilpotent.PaperII.Spherical
