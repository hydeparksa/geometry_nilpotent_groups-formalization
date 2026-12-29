module

public import QINilpotent.PaperI.ExteriorSystem.Sheared

/-! The first equation of eq:extsystem on the ambient group. The
quadratic bracket is exactly cancelled by the product rule for the sheared rows. -/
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
variable [LieModule.IsNilpotent M M] {c : ℕ} (C : CentralFiltration e c)

namespace Measurement

variable (e S) in
noncomputable def paid (Y : L) :=
  orbit S (m.scalar Y) + ∑ j, A.x j m.v •
    multiplied (regular e S θ V (A.x j)) S (eta V.p θ Y (A.p j))

variable (e S) in
noncomputable def vertical (Y : L) (r : ℝ) :=
  m.paid e S Y + r • regular e S θ V (A.x i)

variable (e S) in
noncomputable def horizontal :=
  orbit S (m.scalar X) + ∑ j, A.x j m.v •
    corrected (regular e S θ V (A.x j)) S (eta V.p θ X (A.p j))
      (shear V p A (Mark.avg θ) j X)

noncomputable def velocity (j : ℕ) (Z : L) :=
  eta V.p θ Z (m.ℓ.comp (V.act (Mark.avg θ) X ^ j))

omit [LieModule.IsNilpotent M M] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem velocity_zero (Z : L) : m.velocity 0 Z = eta V.p θ Z m.ℓ := by
  rw [velocity,pow_zero]; rfl

include kill mc hn hs good hy pass strong hc image C

theorem equations :
    ∃ t : ℝ, Curl e R X Y (m.vertical e S Y r) (m.horizontal e S)
      (m.paid e S (e.ad X Y) - orbit S (m.velocity 0 Y) + fun _ => t • ones μ) := by
  obtain ⟨t,h⟩ := m.stationary kill mc hn hs C.smooth good hy pass
  have first := h.orbit (R := R) strong C.smooth
  have sum := Curl.sum Finset.univ fun j =>
    (single (R := R) (A := A) kill mc hn hs good hy strong hc image C j X).scale (A.x j m.v)
  have last := (increment_curl (R := R) (X := X) (Y := Y) C strong
    (closed mc hn hs C.smooth (A.x i) (regular_zero V p A _ image i))).scale r
  have eq := (first.add sum).add last
  rw [smul_zero,add_zero] at eq
  refine ⟨t,?_⟩
  convert eq using 1 <;> try rfl
  funext g
  simp only [paid,velocity_zero,quadraticCost,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,orbit,LinearMap.flip_apply,_root_.map_sum,map_smul,map_add,map_sub,hs.fixed,
    smul_add,Finset.sum_add_distrib]
  abel

end Measurement

end Exterior

end QINilpotent.PaperI
