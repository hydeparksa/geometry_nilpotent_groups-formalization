module

public import QINilpotent.PaperI.TransportEqual.Commute

/-! Pass from free substitutions to the equal-length list with its Haar measure. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} [Fintype α] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {f : Dual ℝ U → G → Hilbert μ} {m : α → U} {s b : ℝ}
    (sys : Powers.System S e (fun j => i (v j)) m T f)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (U₀ : Geometry.Substitution H)
    (bounds : ListBounds T e (fun j => i (v j)) (fun _ => 1) f s b)
    (red : Reduced T) (le : s ≤ b)
variable {d : U} (hd : Definite T d) (mr : ∀ j, m j ∈ radical T)
    {Y : α} (hy : m Y = d) {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)

include H in
theorem with_haar {p : Prop} (proof : ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L], IsAddHaarMeasure (ν.map e.exp.symm) → p) : p := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ν : Measure G := haar
  have hν := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  exact proof ν hν

include H sys U₀ bounds red le hd mr hy

include hl in
theorem free_improve {r : ℝ} (lt : s+b < 1+r) (hr : 0 < r) (hr' : r < 1)
    {a : ℝ} (ha : a < r) (h : RayPower e (rowSize f l) (i (v Y)) a) (j : α) :
    RayPower e (rowSize f l) (i (v j)) r := by
  apply with_haar H
  intro _ _ ν _ _ _ _ _ _ hν
  have list := weighted_letters U₀ v (fun _ => 1) (fun _ => zero_lt_one)
  exact equal_improve H v sys list bounds red le lt hν hd mr hy hl hr hr' ha h j

include hl in
theorem free_primitive (lt : s+b < 1) {p : Hilbert μ} (hp : PolyMoments μ p)
    (h : ∀ t : ℝ, f l (e.exp (t • i (v Y))) = S.T (e.exp (t • i (v Y))) p - p) :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g, f l g = S.T g x - x := by
  apply with_haar H
  intro _ _ ν _ _ _ _ _ _ hν
  have list := weighted_letters U₀ v (fun _ => 1) (fun _ => zero_lt_one)
  exact equal_primitive H v sys list bounds red le lt hν hd mr hy hl hp h

theorem free_commute {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (lt : s+b < 1) (P : Representatives T E) (zero : ExcludeLine e S T (i (v Y)) f)
    (I J : α) (hi : m I ∈ T.first) :
    Commute (P.row hd (m I)) (P.row hd (m J)) := by
  apply with_haar H
  intro _ _ ν _ _ _ _ _ _ hν
  have list := weighted_letters U₀ v (fun _ => 1) (fun _ => zero_lt_one)
  exact equal_commute H v sys list bounds red le lt hν hd mr hy P zero I J hi

end QINilpotent.PaperI.Transport
