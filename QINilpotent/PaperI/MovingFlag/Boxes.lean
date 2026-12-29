module

public import QINilpotent.PaperI.MovingFlag.Compare
public import QINilpotent.PaperI.FreeModel.Substitution

/-! One power saving works at every base for all admissible pairs of letters and rows. -/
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

noncomputable def projection (Q : Split D) : M →ₗ[ℝ] letters Q :=
  (pack Q).toLinearMap.comp (Q.project 0)

noncomputable def ray (F : Cocycle μ G d) (l : Dual ℝ (letters Q)) (X : letters Q)
    (ω : Ω) (r : ℝ) :=
  l (projection Q (F.b (e.exp (r • letter Φ X)) ω))

include reg b b₁ cpt r₁ qi hc in
theorem boxes :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ∀ (j : ι) (v : letters Q) (s : ℚ),
      v ∈ f.layer s → f.w j ≤ s →
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ l : ℝ in atTop, ∀ ω, ∀ u : ℝ, |u| ≤ l →
        |ray Φ F (row f j) v ω u - u/l * ray Φ F (row f j) v ω l| ≤ B₀ * l^(1 - ν) := by
  obtain ⟨d₀,gap⟩ := gap_exists f
  let σ := min d₀ (1/20)
  have hs : 0 < σ := lt_min gap.pos (by norm_num)
  have hd : σ ≤ d₀ := min_le_left _ _
  have hσ : σ ≤ 1/20 := min_le_right _ _
  have save : 1/100 * σ < (1:ℝ)/5/2 := by linarith
  refine ⟨chordGain (1/100) σ,by unfold chordGain; positivity,by unfold chordGain; linarith,
    fun j v s hv hw => ?_⟩
  let E := extension Q W le
  let ρ := W.hom C hc (letter Φ)
  have hρ := W.cont C hc (letter Φ)
  have mark := marked_letter Φ W hc
  obtain ⟨a,z,h,cmp⟩ := comparison P Q b b₁ cpt r₁ K
  have hg := W.graded (graded Q).stratified le (letters Q).subtype
  obtain ⟨A,large⟩ := deterministic_sets P Q W.H hρ hg (pack Q).toLinearMap
    (fun _ => rfl) reg (A := a) (fun ω => (cmp _ (qi ω)).upper) Φ mark E.third (fun _ _ => rfl)
  have H := compare Φ E hρ mark A reg b b₁ cpt r₁ qi (by norm_num) (by norm_num)
    f gap W.substitution hs hd (by norm_num) save large hv hw
  simp_rw [W.hom_lift,map_smul] at H
  exact H

end QINilpotent.PaperI.Moving
