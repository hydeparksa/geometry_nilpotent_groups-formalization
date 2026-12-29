module

public import QINilpotent.PaperII.ShortAxis.Words

/-! Self-adjointness extends the computation on words to every positive eigenvector. The reversal then determines the trace equally on the two halves of the spectrum. -/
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

include t in
theorem compression_positive (b : (coroot α).val v = s • v) (l : 0 < s) :
    compression M x v = k • (coroot α).val v := by
  let H := (coroot α).val
  let w := compression M x v - k • H v
  have a : H w = s • w := by
    change H v = _ at b
    unfold w
    rw [map_sub,d.compression_commutes,b,map_smul,map_smul,
      map_smul,smul_sub,smul_comm k,b]
  have z : w ∈ Submodule.span ℝ (vectors M μ (nodes M Y)) := by rw [d.words]; trivial
  have f (u : V) (m : u ∈ Submodule.span ℝ (vectors M μ (nodes M Y))) : ⟪w,u⟫ = 0 := by
    induction m using Submodule.span_induction with
    | mem u p =>
      obtain ⟨ν,r⟩ := p
      by_cases e : s = ν (coroot α)
      · have g := (d.compression_word q t r).2.2 (e ▸ l)
        unfold w H
        rw [inner_sub_left,d.compression_symm,g,real_inner_smul_right,real_inner_smul_left,
          ← ContinuousLinearMap.adjoint_inner_right,d.torus.sym (coroot α).property,sub_self]
      have g := ContinuousLinearMap.adjoint_inner_left H w u
      rw [show H† = H from d.torus.sym (coroot α).property,a,mem_hSpace.mp r.weight,real_inner_smul_left,
        real_inner_smul_right] at g
      rw [real_inner_comm]
      exact (mul_eq_mul_right_iff.mp g).resolve_left (Ne.symm e)
    | zero => rw [inner_zero_right]
    | add _ _ _ _ i j => rw [inner_add_right,i,j,add_zero]
    | smul _ _ _ i => rw [real_inner_smul_right,i,mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (f w z))

end Context

end QINilpotent.PaperII.Spherical
