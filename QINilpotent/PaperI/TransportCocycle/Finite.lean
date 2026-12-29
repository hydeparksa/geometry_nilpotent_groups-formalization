module

public import QINilpotent.PaperI.TransportCocycle.Conjugation
public import QINilpotent.PaperI.TransportCost.Area

/-! Finite covariance of the conditional area. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
    {u v : ℕ → Values U (Hilbert μ)} {cost : Dual ℝ U → ℝ → Prop}
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}

namespace InnerData

variable (h : InnerData R S F J D)
include h

open Detection
variable {T : Triple U ℝ} {A : Submodule ℝ U}
    {area : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ}
    (hT : Compatible T r.r) (stable : Stable r.r A)
    (win : ∀ Y ∈ D, Windows e S Y (F Y) (costOf e S J F) u)
    (short : ∀ i ∈ A, T.T i ∈ shortPairs (costOf e S J F))
    (lim : IsArea S J T F u area)

include P strong law hT stable win short lim

theorem finite (X : L) (i : A) (Y : D) (t : ℝ) :
    let g := e.exp (t • X)
    let j : A := ⟨motion R g i, motion_mem R stable i.property X t⟩
    let Z : D := ⟨e.Ad g Y,h.ad_mem g Y.property⟩
    S.T g (area i Y) = area j Z + Q S J (bi (T.T j) (R.forward strong F g) (F Z)) +
      Q S J (bi (T.T j) (R.forward strong F g) (rot S g (motion R g) (F Y))) := by
  intro g j Z
  exact Windows.covariance P strong law (win _ Y.property) (win _ Z.property)
    (h.mem Z.property) (short _ j.property) (h.forward P strong g)
    (h.preserves P strong g)
    (fun s => by
      change e.exp (s • e.Ad g Y) * g = _
      rw [← map_smul,e.exp_Ad,inv_mul_cancel_right])
    (h.derivative strong g Y.property) (fun v w => motion_invariant R hT X i v w t)
    (T.skew j) (lim i Y).2 (lim j Z).2

end InnerData

end QINilpotent.PaperI.Transport
