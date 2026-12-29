module

public import QINilpotent.PaperII.Section.Test
public import QINilpotent.PaperII.Section.Translation

/-! Local openness of continuous sections between copies of the same
real vector space. Both degree integrals use an auxiliary Haar measure. -/
@[expose] public section
namespace QINilpotent.PaperII.Section
open Module Filter Topology Set Metric MeasureTheory Measure Degree
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {s F g h : L → L} {χ ψ η : L → ℝ} {x y : L} {r : ℝ}

omit [NormedSpace ℝ L] [FiniteDimensional ℝ L] in
theorem clearance {K : Set L} (c : IsCompact K) (hs : Continuous s) (h : y ∉ s '' K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, 3 * δ ≤ dist (s z) y := by
  obtain ⟨ε,p,d⟩ := Metric.mem_nhds_iff.mp ((c.image hs).isClosed.isOpen_compl.mem_nhds h)
  refine ⟨ε / 3,by positivity,fun z hz => ?_⟩
  have a : ε ≤ dist (s z) y :=
    le_of_not_gt fun t => d (mem_ball.mpr t) (mem_image_of_mem _ hz)
  linarith

theorem image_nhds (hs : Continuous s) (hF : Continuous F)
    {K : Set L} (k : K ∈ 𝓝 x) (e : ∀ z ∈ K, F (s z) = z) : s '' K ∈ 𝓝 (s x) := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  obtain ⟨R,pR,a⟩ := nhds_basis_closedBall.mem_iff.mp k
  let χ : ContDiffBump x := ⟨R / 2,R,half_pos pR,half_lt_self pR⟩
  have sub : tsupport ⇑χ ⊆ K := χ.tsupport_eq ▸ a
  have n : s x ∉ s '' tsupport (fderiv ℝ ⇑χ) := by
    rintro ⟨z,hz,eq⟩
    have d := e z (sub (tsupport_fderiv_subset ℝ hz))
    rw [eq,e x (mem_of_mem_nhds k)] at d
    subst z
    exact away_derivative χ.eventuallyEq_one hz
  obtain ⟨δ,pδ,gap⟩ := clearance (χ.hasCompactSupport.fderiv ℝ).isCompact hs n
  refine Metric.mem_nhds_iff.mpr ⟨δ,pδ,fun y hy => ?_⟩
  by_contra miss
  obtain ⟨ρ,pρ,avoid⟩ := clearance χ.hasCompactSupport.isCompact hs
    (show y ∉ s '' tsupport ⇑χ from fun t => miss (image_mono sub t))
  obtain ⟨g,ζ,u,d,v,j,pos⟩ := test (addHaar : Measure L) hs hF χ.contDiff χ.hasCompactSupport
    χ.eventuallyEq_one (fun z hz => e z (sub hz)) (lt_min pρ pδ)
  exact pos.ne' (translate addHaar (min_le_right ρ δ)
    (fun z hz => by linarith [avoid z hz,min_le_left ρ δ]) gap (mem_ball.mp hy)
    χ.contDiff χ.hasCompactSupport d j u v)

end QINilpotent.PaperII.Section
