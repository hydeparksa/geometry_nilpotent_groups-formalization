module

public import QINilpotent.PaperI.ScaleDyadic.Ray

/-! Each coordinate satisfies a linear recursion with a polynomial forcing term in strictly earlier coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G]
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) (Q : Split D)
variable (e : ExpChart G L)

noncomputable def piece (i n : ℕ) (x : L) (ω : Ω) := Q.pr i (F.ray Q e n x ω)

noncomputable def low (i n : ℕ) (x : L) (ω : Ω) := Q.head i (F.ray Q e n x ω)

noncomputable def error (i n : ℕ) (x : L) (ω : Ω) :=
  Q.cross i (dy n) (F.low Q e i n x ω) (F.low Q e i n x (F.shift (atRay e n x) ω))

omit [IsProbabilityMeasure μ] in
theorem piece_mem (i n : ℕ) (x : L) : HasMoments μ (F.piece Q e i n x) :=
  (F.ray_mem Q e n x).linear _

theorem error_mem (i n : ℕ) (x : L) : HasMoments μ (F.error Q e i n x) := by
  have h : HasMoments μ (F.low Q e i n x) := (F.ray_mem Q e n x).linear _
  exact (h.pair (h.shift (F.mp _))).poly (Q.poly_cross i (.const (dy n))
    (.linear (LinearMap.fst ℝ M M)) (.linear (LinearMap.snd ℝ M M)))

omit [IsProbabilityMeasure μ] in
theorem piece_double (i n : ℕ) (x : L) :
    F.piece Q e i (n+1) x =ᵐ[μ] fun ω =>
      (1/2 : ℝ)^(i+1) • (F.piece Q e i n x ω +
        F.piece Q e i n x (F.shift (atRay e n x) ω) + F.error Q e i n x ω) := by
  filter_upwards [F.ray_double Q e n x] with ω hw
  rw [piece,hw,Q.pr_dil,Q.triangular]
  rfl

end Cocycle

end QINilpotent.PaperI.Scaling
