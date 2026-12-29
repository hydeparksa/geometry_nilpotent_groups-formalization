module

public import QINilpotent.PaperI.Classification.Forget
public import QINilpotent.PaperI.HullEndpoint.Metric
public import QINilpotent.PaperI.MarkedConclusion.Theorem

/-! From a based quasi-isometry for word distances to a Lie group isomorphism. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped Pointwise ContDiff
open Mark Cuts Geometry Estimates

universe u w
variable {L : Type u} {G H M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {c m : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)
    (FR : Heat.Input.{0,w})
include C D FR

theorem iso_of_word {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ} {f : G → H} (qi : WordQI B R K f) :
    ∃ g : G ≃ₜ* H, SmoothIso e d g := by
  obtain ⟨Ω,mΩ,μ,hμ,F,S,θ,J,h,mom,reg,word,hc,hz,_⟩ :=
    Hull.stationary_word C D b₀ b₁ r₀ r₁ qi
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨P,hP⟩ := h.cuts C
  have rig := h.th_main Q C mom (reg Q) b₀ b₁ r₀ r₁ word hc hz FR
    Q.ordinary hP (Q.project_surj 0) (fun x => (Q.first_ker x).mp)
  exact rig.isomorphism C D Q.ordinary

end QINilpotent.PaperI.Scaling
