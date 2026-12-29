module

public import QINilpotent.PaperI.PowerCosts.Shift

/-! The full, unprojected first increment enters the linear term in the error. The affine lemma includes ties for any number of longest letters. -/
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
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (sys : System S e (fun j => i (v j)) x T u)
    (list : Letters σ e (fun j => i (v j)) a)
    {d d' : ℝ} (hd : 0 < d) (le : ∀ j, a j ≤ d)
    (box : ∀ l, BoxCost d (sample σ (sys.R.row l)))

include H hν list hd le box

theorem System.affine_paid (l : Dual ℝ U) {b : Ω → ℝ} (hb : PolyMoments μ b) :
    Paid e ν σ μ d (fun g ω => l (sys.R.f g ω) * b (sys.R.P.shift g ω)) := by
  let := hν
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  let h := (sys.R.regular l).continuous
  have alt (j : ι) : Alternative ν σ sys.R.strong (stratifiedLaw H) (i (v j))
      (paired ν (normalised σ d (sys.R.row l)) (normalised_cont σ d h)) := by
    let I := list.letter sys.R.strong sys.R.P j
    have V := (sys.equations j).row_velocity l
    have p := (sys.equations j).speed_poly l
    rcases (le j).eq_or_lt with q|q
    · rw [← q]
      exact Or.inl (I.fixed (stratifiedLaw H) h V p)
    exact Or.inr (I.split (stratifiedLaw H) h V (.short p q))
  obtain ⟨_,A⟩ := Areas.affine H v sys.R.strong sys.R.P sh hd h (sys.R.row_add l) (box l) alt
  let y := asField hb.all
  have he : ⇑y =ᵐ[μ] b := asField_ae _
  have py : PolyMoments μ y := hb.congr he.symm
  exact sys.R.product_paid l py he (A.product_fixed H v sys.R.strong sys.R.P sh py)

end QINilpotent.PaperI.Powers
