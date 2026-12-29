module

public import QINilpotent.PaperI.UpperCharacter.Theorem

/-! The marked quadratic on the clock has only supported regular squares. Finite maxima are taken over letters, with no simultaneous attainment of powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [SFinite ν] [FiniteDimensional ℝ U]
include H sys raw list W hν

omit hν [FiniteDimensional ℝ U] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L]
    [BorelSpace L] [IsProbabilityMeasure μ] in
theorem Trial.supported_box (k : ι) (ne : A.p k P.y ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ b+b < d-2 ∧ BoxCost b (sample σ (sys.R.row (A.x k))) := by
  let z := fun j => scale δ q j * infima e (fun j => i (v j)) u (A.x k) j
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image z ⟨.clock,Finset.mem_univ _⟩
  have cmp : z j < (d-2)/2 := W.support k ne j
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt cmp
    (by linarith [W.above (Plan.supported ne)] : 0 < (d-2)/2))
  obtain ⟨a,p⟩ := max_lt_iff.mp hb
  have bound : Below (infima e (fun j => i (v j)) u) δ q (A.x k) b :=
    fun m => (hj m (Finset.mem_univ m)).trans_lt a
  exact ⟨b,p.le,by linarith,(of_price H v sys raw list bound .clock).box⟩

omit hν [BorelSpace L] [FiniteDimensional ℝ U] [SFinite ν] [ν.IsInvInvariant]
    [ν.IsMulRightInvariant] in
theorem Trial.marked_time :
    Paid e ν σ μ (d-2) (fun g ω => T.T (sys.R.f g ω) (sys.R.f g ω) P.y) := by
  have sq (k : ι) (ne : A.p k P.y ≠ 0) :
      Paid e ν σ μ (d-2) (fun g ω => A.x k (sys.R.f g ω) * A.x k (sys.R.f g ω)) := by
    obtain ⟨b,hb,hb',bound⟩ := W.supported_box H v sys raw list k ne
    let x := sys.R.first.map (A.x k)
    have h := Kernels.scalar_boxes x hb bound
    exact Loops.paid_boxes (Kernels.product_varies x x) (Kernels.times h h) hb'
  refine (Paid.all fun k => Paid.active (LinearMap.id : Dual ℝ ℝ) (A.p k P.y) (sq k)).congr ?_
  intro g ω
  rw [A.tensor]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [LinearMap.id_apply,(A.first P.y).mp P.time k]
  ring

end QINilpotent.PaperI.Upper
