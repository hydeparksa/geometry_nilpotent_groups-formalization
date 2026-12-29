module

public import QINilpotent.PaperI.AuditMoving.Law

/-! For each prescribed positive smooth weight the moving source averages have invariant weak cluster laws on the actual compact hull. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Scaling Geometry Metric Measure
open scoped NNReal ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)
attribute [local instance] gradedMetric graded_left

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (T : Hull.Motion G Ω)
    [MeasurableSpace L] [BorelSpace L] (η : Measure L) [IsAddHaarMeasure η]
    (φ : L → ℝ) {R : ℕ → ℝ} {ξ : ℕ → Ω} {μ : ProbabilityMeasure Ω}

variable {T η φ} (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ)
    (mass : (∫ y, φ y ∂η) = 1) (hr : Tendsto R atTop atTop)
include sm co mass hr

theorem ScaledLimit.invariant (pos : ∀ i, 0 < R i) (h : ScaledLimit T η φ P R ξ μ) :
    T.Invariant μ := by
  let I : Identification P P := ⟨LinearEquiv.refl ℝ L,fun _ _ => rfl,fun _ => rfl⟩
  let W := Free.model (letters P) (Nat.succ_pos c)
  let _ := borel W.G
  have : BorelSpace W.G := ⟨rfl⟩
  obtain ⟨ν,χ,haar,_,right,_,k⟩ := h.transfer I W (Nat.le_succ c) sm co mass hr pos
  exact k.invariant (source_cont I W _) hr pos (source_onto I W _)

theorem density_limit (P : Split C) (T : Hull.Motion G Ω) (ξ : ℕ → Ω) (nn : 0 ≤ φ) :
    ∃ (s : ℕ → ℕ) (μ : ProbabilityMeasure Ω), StrictMono s ∧ (∀ i, 0 < R (s i)) ∧
      ScaledLimit T η φ P (R ∘ s) (ξ ∘ s) μ ∧ T.Invariant μ := by
  let ν : ProbabilityMeasure L := ⟨η.withDensity (fun x => ENNReal.ofReal (φ x)), by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (sm.continuous.integrable_of_hasCompactSupport co)
        (Eventually.of_forall nn),mass,ENNReal.ofReal_one]⟩
  let F (i : ℕ) (x : L) := T.act (e.exp (P.dil (R i) x)) (ξ i)
  have hc (i : ℕ) : Continuous (F i) :=
    (T.orbit _).comp (e.exp.continuous.comp (P.dil _).continuous_of_finiteDimensional)
  let q (i : ℕ) := ν.map (F i)
  have eq (i : ℕ) (f : C(Ω,ℝ)) :
      (∫ x, f x ∂(q i : Measure Ω)) = ∫ y, φ y * f (F i y) ∂η := by
    unfold q
    rw [ProbabilityMeasure.toMeasure_map,integral_map
      (hc i).aemeasurable f.continuous.aestronglyMeasurable]
    change (∫ x, f (F i x) ∂η.withDensity (fun y => ENNReal.ofReal (φ y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul sm.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually (eventually_gt_atTop 0))
  obtain ⟨μ,s,hs,lim⟩ := CompactSpace.tendsto_subseq (fun i => q (i + N))
  have pos (i : ℕ) := hN (s i + N) (Nat.le_add_left _ _)
  have st : StrictMono (fun i => s i + N) := fun i j h => Nat.add_lt_add_right (hs h) _
  have t : ScaledLimit T η φ P (R ∘ fun i => s i + N) (ξ ∘ fun i => s i + N) μ := by
    intro f
    have u := (ProbabilityMeasure.continuous_integral_of_compactSpace f).continuousAt.tendsto.comp lim
    simpa only [Function.comp_def,eq,F] using u
  exact ⟨_,μ,st,pos,t,t.invariant sm co mass (hr.comp st.tendsto_atTop) pos⟩

end QINilpotent.PaperI.Moving
