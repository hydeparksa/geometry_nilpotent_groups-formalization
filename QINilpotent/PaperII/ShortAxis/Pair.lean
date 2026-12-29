module

public import QINilpotent.PaperII.ShortAxis.Spectrum

/-! Taking the trace of the paired positive and negative spectral halves avoids counting root multiplicities. -/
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
theorem compression_pair (g : Reversal M J) :
    compression M x * (coroot α).val + J * (compression M x * (coroot α).val) * J =
      k • ((coroot α).val * (coroot α).val) := by
  let H := (coroot α).val
  obtain ⟨b,w,h⟩ := symmetric_basis (d.torus.sym (coroot α).property)
  apply ext_basis b
  intro i
  have a : H (b i) = w i • b i := by unfold H; rw [h,Adapted.diagonal_apply]
  have z : H (J (b i)) = -w i • J (b i) := by
    have e := g.twist _ d.derived_coroot (b i)
    rw [d.torus.sym (coroot α).property,a,map_smul] at e
    rw [neg_smul,e,neg_neg]
  change compression M x (H (b i)) + J (compression M x (H (J (b i)))) = k • H (H (b i))
  rw [z,a,map_smul,map_smul,map_smul,map_smul]
  rcases lt_trichotomy (w i) 0 with l|l|l
  · rw [d.compression_negative q a l,d.compression_positive q t z (neg_pos.mpr l),z,a,
      map_smul,map_smul,g.square]
    module
  · simp only [l,neg_zero,zero_smul,smul_zero,zero_add]
  · rw [d.compression_positive q t a l,a,d.compression_negative q z (neg_neg_of_pos l),
      map_zero,smul_zero,add_zero,smul_comm (w i)]

theorem compression_trace (g : Reversal M J) :
    tr (compression M x * (coroot α).val) = 2 := by
  obtain ⟨k,t,l⟩ := d.top_moment
  have a := congrArg tr (d.compression_pair q t g)
  have f : J * J = 1 := ContinuousLinearMap.ext g.square
  rw [map_add,cyclic (J*_ ) J,← mul_assoc,f,one_mul,map_smul,smul_eq_mul,l,q] at a
  linarith

end Context

end QINilpotent.PaperII.Spherical
