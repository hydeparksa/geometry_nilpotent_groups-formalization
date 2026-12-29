module

public import QINilpotent.PaperI.ExteriorChain.Tower
public import QINilpotent.PaperI.ExteriorSystem.Terminal
public import QINilpotent.PaperI.ExteriorSelect.Iterate

/-! The actual tower, indexed by the successive actions of the exterior letter. -/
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
variable (b : FirstMap e (Mark.avg θ) I) (hY : V.p (Mark.avg θ Y) = A.s i)
namespace Measurement

variable (e S) in
noncomputable def field (Y : L) : ℕ → ℕ → G → Hilbert μ
  | 0,j => m.vertical e S ((e.ad X ^ j) Y) (if j = 0 then 1 else 0)
  | h+1,j => orbit S (m.velocity h ((e.ad X ^ j) Y))

variable (e S) in
noncomputable def source : ℕ → G → Hilbert μ
  | 0 => m.horizontal e S
  | h+1 => orbit S (m.velocity h X)

omit [LieModule.IsNilpotent M M] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem field_succ (j : ℕ) :
    m.field e S Y 0 (j+1) = m.paid e S (e.ad X ((e.ad X ^ j) Y)) := by
  simp [field,vertical,pow_succ',mul_apply_eq_comp]

include kill mc hn hs good hy strong hc image C b hY

theorem top (j : ℕ) :
    ∃ d : Hilbert μ, Curl e R X ((e.ad X ^ j) Y) (m.field e S Y 0 j) (m.source e S 0)
      (m.field e S Y 0 (j+1) - m.field e S Y (0+1) j + fun _ => d) := by
  have pass' : V.p (Mark.avg θ ((e.ad X ^ j) Y)) -
      (if j = 0 then (1:ℝ) else 0) • A.s i ∈ (Detection.tensor V p).common := by
    cases j with
    | zero => simp [hY]
    | succ j =>
      simpa only [ite_eq_right (Nat.succ_ne_zero _),zero_smul,sub_zero] using
        shifted_passive V p kill A b hc image X i hy hY j
  obtain ⟨t,ht⟩ := m.equations (R := R) kill mc hn hs good (inner_iterate b X hy j) pass'
    strong hc image C
  rw [field_succ]
  exact ⟨_,ht⟩

theorem tower : Tower e R X (fun j => (e.ad X ^ j) Y) m.k (c+1) m.coeff
    (regular e S θ V (A.x i)) (m.field e S Y) (m.source e S) := by
  have top' := m.top (R := R) kill mc hn hs good hy strong hc image C b hY
  refine ⟨?_,?_,integral_continuous strong,?_,?_,?_⟩
  · intro j l
    cases j with
    | zero => exact (top' l).choose_spec.v
    | succ j => exact strong _
  · intro j
    cases j with
    | zero => exact (top' 0).choose_spec.w
    | succ j => exact strong _
  · intro j
    cases j with
    | zero =>
      rw [field_succ,C.ad_power_zero,map_zero,paid_zero]
    | succ j =>
      rw [field,pow_succ',mul_apply_eq_comp,C.ad_power_zero,map_zero,velocity_nil]
      exact funext fun _ => map_zero _
  · rintro (_|j) _ l
    · exact top' _
    · refine ⟨0,?_⟩
      rw [show (fun _ : G => (0 : Hilbert μ)) = 0 by rfl,add_zero,field,field,field,
        source,pow_succ',mul_apply_eq_comp]
      exact m.middle mc hn hs (inner_iterate b X hy l) strong C.smooth _
  · intro j
    exact m.last mc hn hs strong image C
end Measurement

end Exterior

end QINilpotent.PaperI
