module

public import QINilpotent.PaperI.ExteriorSystem.Measured
public import QINilpotent.PaperI.CycleNormal.Equations

/-! The scalar stationary curl and the passive marking correction.
The constant left by centring is kept explicitly. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
open Detection Loops Transport
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    {I : LieIdeal ℝ M} {V : Piece I (Mark.second I) U} {p : Dual ℝ M}
    {n : ℕ} {A : Ordered.Diagonal (Detection.tensor V p) (Fin n)} {i : Fin n}
    (m : Measurement V p A (Mark.avg θ) X i)
    (kill : ∀ a ∈ Detection.fourth I, p a = 0)
    (mc : MC e S θ) (hn : Attains I θ)
    (hs : Stationary S) (law : smoothLaw e)
    (good : ∀ z, Well (fluct (θ z)))
variable (hy : Y ∈ FirstMap.inner (Mark.avg θ) I)
    {r : ℝ} (pass : V.p (Mark.avg θ Y) - r • A.s i ∈ (Detection.tensor V p).common)
    (strong : S.Strong) (hc : Central I)
    (image : ∀ a v, V.act (Mark.avg θ) a v ∈ (Detection.tensor V p).first)

namespace Measurement
noncomputable def scalar (a : L) := fluct (θ a) m.φ

noncomputable def quadraticCost (Y : L) :=
  ∑ j, A.x j m.v • wedge A j (eta V.p θ X) (eta V.p θ Y)

include pass in
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem mark :
    (Detection.tensor V p).T m.v (V.p (Mark.avg θ Y)) = -(r • A.x i) := by
  ext w
  have he := (Detection.tensor V p).mem_common.mp pass m.v w
  rw [map_sub,map_smul,A.last,m.one,one_mul,sub_eq_zero] at he
  rw [(Detection.tensor V p).skew,he,LinearMap.neg_apply,LinearMap.smul_apply]

include kill mc hn hs law good hy pass in
omit [FiniteDimensional ℝ L] in
theorem stationary :
    ∃ c : ℝ, StationaryCurl S e X Y (m.scalar X) (m.scalar Y)
      (m.scalar (e.ad X Y) - eta V.p θ Y m.ℓ - r • eta V.p θ X (A.x i) -
        m.quadraticCost Y + c • ones μ) := by
  obtain ⟨z,hz,hcurl⟩ := mc.centred hs law X Y
  refine ⟨m.φ (mean μ z),fun u hu => ?_⟩
  have he := hcurl m.φ u hu
  simp only [twistDefect,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.comp_apply] at he
  rw [m.linear hn,m.mixed kill hn hy,m.mark pass,map_neg,map_smul,← sub_eq_add_neg] at he
  have eq : fluct z m.φ = m.quadraticCost Y - m.φ (mean μ z) • ones μ := by
    rw [fluct_apply,LinearMap.sub_apply,simple_apply,m.quadratic kill hn good hz]
    rfl
  rw [eq,sub_sub_eq_add_sub,add_sub_right_comm] at he
  exact he

omit [FiniteDimensional ℝ L] in
include mc hn hs law hy in
theorem twisted [LieModule.IsNilpotent M M] (l : Dual ℝ U) :
    StationaryCurl S e X Y (eta V.p θ X l) (eta V.p θ Y l)
      (eta V.p θ (e.ad X Y) l - eta V.p θ Y (l.comp (V.act (Mark.avg θ) X))) := by
  intro u hu
  have he := mc.eta_closed hs law hn V X Y l u hu
  rw [Coeff.row,Coeff.row] at he
  change _ = ⟪_ + eta V.p θ Y (-(l.comp (V.act (Mark.avg θ) X))) -
    eta V.p θ X (-(l.comp (V.act (Mark.avg θ) Y))),u⟫ at he
  have zero : V.act (Mark.avg θ) Y = 0 := LinearMap.ext (FirstMap.action_zero V hy)
  rw [zero,LinearMap.comp_zero,neg_zero,map_zero,sub_zero,map_neg,← sub_eq_add_neg] at he
  exact he

end Measurement

end Exterior

end QINilpotent.PaperI
