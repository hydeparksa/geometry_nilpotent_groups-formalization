module

public import QINilpotent.PaperI.MovingCone.Limit

/-! Paper I §18, le:fixedflag. All origins and all maps in the given family use the same exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable {P Q} (Φ : Identification P Q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ G d}
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))

variable {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n) (le : m ≤ n)
    {ι : Type*} [Fintype ι] (f : Flag.Frame (extension Q W le).stratified.tensor ι)

def Fixed (U : ℕ → G → H) (p : Dual ℝ (letters Q)) (X : letters Q) (ν : ℝ) : Prop :=
  ∃ (a : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ Tendsto a atTop (𝓝 (p X)) ∧ ∀ k g t,
    |sample Φ p X (rebased (U k) g) t - t * a k| ≤ C * (1+|t|)^(1-ν)

variable {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {U : ℕ → G → H}
    (cover : ∀ k g, ∃ ω, originalMap F ω = rebased (U k) g)
    (base : ∀ k, U k 1 = 1) (lim : ConeLimit Φ r U)

include b b₁ cpt r₁ qi hr cover base lim

theorem fixed_of_chords (p : Dual ℝ (letters Q)) (X : letters Q)
    {ν J : ℝ} (hν : 0 < ν) (hn : ν < 1) (hJ : 0 ≤ J)
    (chord : ∀ᶠ l : ℝ in atTop, ∀ ω, ∀ u : ℝ, |u| ≤ l →
      |ray Φ F p X ω u - u/l * ray Φ F p X ω l| ≤ J * l^(1 - ν)) :
    Fixed Φ U p X ν := by
  obtain ⟨A,C₀,hC,h⟩ := slope_uniform hν hn hJ chord
  have raw (k : ℕ) : ∃ ω, originalMap F ω = U k := by
    obtain ⟨ω,hω⟩ := cover k 1
    refine ⟨ω,hω.trans ?_⟩
    ext x
    simp [rebased,base]
  choose w hw using raw
  have slope (ω : Ω) : Tendsto
      (fun r => sample Φ p X (originalMap F ω) r / r) atTop (𝓝 (A ω)) := by
    have d := slope_error tendsto_id (f := ray Φ F p X ω) (A := fun _ => A ω) hν hn hC (h ω)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp_rw [ray_sample] at d
    exact d
  refine ⟨fun k => A (w k),C₀,hC,?_,fun k g t => ?_⟩
  · have d := slope_error hr (f := fun k => ray Φ F p X (w k) (r k))
      (A := fun k => A (w k)) hν hn hC (fun k => h _ _)
    simp_rw [ray_sample,hw] at d
    exact tendsto_of_tendsto_of_dist (lim.sample hr p X) d
  · obtain ⟨ω,hω⟩ := cover k g
    obtain ⟨a,_,_,cmp⟩ := comparison P Q b b₁ cpt r₁ K
    have upper := (cmp _ (qi (w k))).upper
    have h₀ := slope (w k)
    have h₁ := slope ω
    rw [hw] at h₀ upper
    rw [hω] at h₁
    have eq := same_slope Φ p X upper g h₀ h₁
    rw [← hω,← ray_sample]
    simpa only [eq] using h ω t

include reg hc in
theorem fixedflag :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ∀ (j : ι) (v : letters Q) (s : ℚ),
      v ∈ f.layer s → f.w j ≤ s → Fixed Φ U (row f j) v ν := by
  obtain ⟨ν,hν,hn,est⟩ := boxes Φ reg b b₁ cpt r₁ qi W hc le f
  refine ⟨ν,hν,hn,fun j v s hv hw => ?_⟩
  obtain ⟨J,hJ,h⟩ := est j v s hv hw
  exact fixed_of_chords Φ b b₁ cpt r₁ qi hr cover base lim _ _ hν hn hJ h

end QINilpotent.PaperI.Moving
