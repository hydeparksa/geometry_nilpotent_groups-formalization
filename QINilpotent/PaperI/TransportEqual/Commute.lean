module

public import QINilpotent.PaperI.TransportEqual.Primitive

/-! Exclusion and separation of the passive eigenspaces on a list containing the positive letter. Additional letters are allowed in the exclusion statement. -/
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
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (bounds : ListBounds T e (fun j => i (v j)) (fun _ => 1) f s b)
    (red : Reduced T) (le : s ≤ b) (lt : s+b < 1)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
variable {d : U} (hd : Definite T d) (mr : ∀ j, m j ∈ radical T)
    {Y : α} (hy : m Y = d) {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)

def ExcludeLine (e : ExpChart G L) (S : Action G (Hilbert μ)) (T : Triple U ℝ)
    (X : L) (f : Dual ℝ U → G → Hilbert μ) :=
  ∀ l ∈ (radical T).dualAnnihilator, (∃ p : Hilbert μ, PolyMoments μ p ∧
    ∀ t : ℝ, f l (e.exp (t • X)) = S.T (e.exp (t • X)) p - p) → l = 0

include H sys list hν

omit [SFinite ν] [FiniteDimensional ℝ U] in
theorem equal_exclude (Y : α) (raw : RawRows e (fun j => i (v j)) f)
    (zero : ExcludeLine e S T (i (v Y)) f) :
    ∀ l ∈ (radical T).dualAnnihilator,
      High (Square μ) (ν.map e.exp.symm) (sys.R.source e ν σ l) → l = 0 := by
  intro l hl hh
  obtain ⟨p,hp,h⟩ := Ordered.primitive H v sys hν list raw l hh
  exact zero l hl ⟨p,hp,fun _ => h _⟩

include bounds red le lt hd mr hy

theorem equal_commute {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : Representatives T E) (zero : ExcludeLine e S T (i (v Y)) f)
    (I J : α) (hi : m I ∈ T.first) :
    Commute (P.row hd (m I)) (P.row hd (m J)) := by
  obtain ⟨K,q⟩ := equal_equation H v sys list bounds red le (le_refl 0)
    (by simpa only [add_zero] using lt) hν P
  refine q.commute hd red mr hy ?_ I J hi
  intro l hl hh
  apply equal_exclude H v sys list hν Y bounds.raw zero l hl
  change High _ _ (atHeight 0 (sys.R.source e ν σ l)) at hh
  rwa [atHeight_id] at hh

end QINilpotent.PaperI.Transport
