module

public import QINilpotent.PaperI.PowerContinuation.Steps

/-! The initial estimate and finite continuation give the exact physical exponents on the last list. The argument reaches the endpoint directly. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}
variable {f : Flag.Frame t κ} {w : ι → ℚ} {σ : DyadicLaw G} {a : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)

    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] [Fintype κ] [FiniteDimensional ℝ Z]
    (M : Measured S e (fun j => i (v j)) x t u) (J : Substitution H)
    (h : Marks f x w) (raw : RawRows e (fun j => i (v j)) u)
    {B : Submodule ℝ U} (off : TwoSlow t B) {γ : ℝ} (hg : γ ∈ Ico (0:ℝ) 1)
    (imp : Improved e (fun j => i (v j)) u B γ)

include M J h raw

theorem Measured.advance {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) 1)
    {α : Type*} [Fintype α] {A : Expansion t x (fun j => travel θ (w j)) α}
    (fit : A.Fits e (fun j => i (v j)) u) :
    Effective e (fun j => i (v j)) u f w θ := by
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
  let b := Module.finBasis ℝ Z
  have letters := weighted_letters J v (fun j => travel θ (w j)) fun j =>
    one_pos.trans_le (one_le_travel ht.1.le (h.bounds j).1)
  have joint := M.joint H v hν raw f.e b letters fit fun j => travel_three ht (h.bounds j).2
  exact M.effective H v hν letters h ht raw joint

include off hg imp in
theorem Measured.endpoint : Effective e (fun j => i (v j)) u f w 1 := by
  obtain ⟨θ,ht,m⟩ := initial_parameter hg
  have start := M.advance H v J h raw ht (initial_fit h ht.1 hg m off raw imp)
  refine steps_to_one ht start fun r s ε hr hs he small le close eff => ?_
  exact M.advance H v J h raw hs (later_fit h hr hs he small le close eff)

end QINilpotent.PaperI.Powers
