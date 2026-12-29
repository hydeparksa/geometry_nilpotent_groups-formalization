module

public import QINilpotent.PaperI.ExteriorSystem.Stationary
public import QINilpotent.PaperI.ExteriorWeak.Corrected

/-! The measured first rows are ordinary increments. For each of
them the shear correction adds a scalar square only on the exterior arm. -/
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

variable (e S θ) in
noncomputable def regular (V : Piece I (Mark.second I) U) (l : Dual ℝ U) :=
  Scalar.integral e S ((eta V.p θ).flip l)

include mc hn hs image
include law in
omit [FiniteDimensional ℝ L] image in
theorem closed (l : Dual ℝ U)
    (h : ∀ a v, l (V.act (Mark.avg θ) a v) = 0) : Scalar.Closed S e ((eta V.p θ).flip l) := by
  intro a b u hu
  have he := mc.eta_closed hs law hn V a b l u hu
  have hz (x : L) : (mc.rho hs law hn V).rows.s x l = 0 := by
    rw [Coeff.row,neg_eq_zero]
    exact LinearMap.ext (h _)
  rw [hz,hz,map_zero,map_zero,sub_zero,add_zero] at he
  exact he

include kill hc hy

omit [FiniteDimensional ℝ L] in
include law in
theorem sheared (j : Fin n) (X : L) :
    StationaryCurl S e X Y (eta V.p θ X (A.p j)) (eta V.p θ Y (A.p j))
      (eta V.p θ (e.ad X Y) (A.p j) -
       shear V p A (Mark.avg θ) j X • eta V.p θ Y (A.x j)) := by
  intro u hu
  have he := (lifted V p A kill).curl hs law mc hn hc
    (lifted_zero V p kill A _ image) j X Y u hu
  change _ = ⟪eta V.p θ (e.ad X Y) (A.p j) -
    ((eta V.p θ).flip (A.x j)) (shear V p A (Mark.avg θ) j X • Y -
      shear V p A (Mark.avg θ) j Y • X),u⟫ at he
  rw [shear_inner _ _ _ _ hy,zero_smul,sub_zero,map_smul] at he
  exact he

include good strong C in
theorem single (j : Fin n) (X : L) :
    let f := regular e S θ V (A.x j)
    Curl e R X Y (multiplied f S (eta V.p θ Y (A.p j)))
      (corrected f S (eta V.p θ X (A.p j)) (shear V p A (Mark.avg θ) j X))
      (multiplied f S (eta V.p θ (e.ad X Y) (A.p j)) +
        orbit S (Measurement.wedge A j (eta V.p θ X) (eta V.p θ Y))) := by
  refine corrected_curl (α := (eta V.p θ).flip (A.x j)) (β := (eta V.p θ).flip (A.p j))
    R C strong ?_ (fun _ => (good _ _).all) (fun _ => (good _ _).all) _
    (sheared kill mc hn hs C.smooth hy hc image j X)
  exact closed mc hn hs C.smooth _ (regular_zero V p A (Mark.avg θ) image j)

end Exterior

end QINilpotent.PaperI
