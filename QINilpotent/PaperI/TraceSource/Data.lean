module

public import QINilpotent.PaperI.TraceEquations.Mixed
public import QINilpotent.PaperI.TraceHeat.Input

/-! The physical data used in the trace argument. The concrete instance below is obtained from the two markings and the ordinary powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [Fintype ι]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

noncomputable def costs (u : Dual ℝ U → G → Hilbert μ) (l : Dual ℝ U) (x : G) (p : ℝ≥0∞) :=
  size p (u l x)

structure Source (e : ExpChart G L) (S : Action G (Hilbert μ)) (f : Flag.Frame T ι) where
  c : ℕ
  n : ℕ
  bound : c ≤ n
  positive : 0 < n
  C : CentralFiltration e c
  N : Submodule ℝ L
  D : Subgroup G
  P : L →ₗ[ℝ] U
  J : Submodule ℝ U → Subgroup G
  mark : L →ₗ[ℝ] Dual ℝ U
  u : Dual ℝ U → G → Hilbert μ
  k : U → G → ℝ≥0∞ → ℝ
  spatial : Spatial S
  strong : S.Strong
  row : ∀ l, ∃ α, PhysicalRow e S D N (u l) α
  inner : e.matches D N
  over : ∀ B, e.matches (J B) (N ⊓ B.comap P)
  onto : ∀ x, ∃ X ∈ N, P X = x
  zero : ∀ Y ∈ derived e N, P Y = 0
  bracket : ∀ X ∈ N, ∀ Y ∈ N, mark (e.ad X Y) = (T.T.flip (P X)).flip (P Y)
  len : ∀ l, Length D (costs u l)
  rows : RowSize D (costs u)
  raw : ∀ l X, RayPower e (costs u l) X 1
  powers : GroupPowers e N P f (costs u) D (J T.first)
  strict : Strict (ratio c) (regularCost T D (costs u)) (regularCost T (J T.first) (costs u))
  base : ∀ x, ∀ Y ∈ derived e N, RayPower e (k x) Y 1 ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, k x (e.exp (t • Y)) 2 ≤ ε * t)
  kappa : ∀ Y ∈ derived e N, ∀ w ∈ Icc (0:ℝ) (1/2), RayPower e (costs u (mark Y)) Y w →
    ∀ i d, 1 - (f.w i:ℝ)/2 + w/2 < d → RayPower e (k (f.e i)) Y d
  trial : ∀ {κ V : Type} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V n) (v : Basis κ ℝ V) (X : κ → L) (_ : ∀ j, X j ∈ N),
    let r := F.hom C bound (v.constr ℝ X)
    Nonempty (Trial (action S r) F.e (fun j => F.i (v j))
      (fun j => P (X j)) (fun j => mark (X j)) T (fun l => u l ∘ r) (fun x => k x ∘ r))

end QINilpotent.PaperI.Traces
