module

public import QINilpotent.PaperI.MovingLift.Definition
public import QINilpotent.PaperI.MovingComponent.Data
public import QINilpotent.PaperI.Classification.Forward

/-! Marked rigidity on a single ergodic component gives a Lie lift of its block. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

open Hull
universe u w
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ) (erg : (T.motion π).Ergodic μ)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (r₀ : IsCompact E) (r₁ : E ∈ 𝓝 (1 : H))

    (FR : Estimates.Heat.Input.{0,w})

include inv erg b₀ b₁ r₀ r₁ FR

theorem component_liftable : Liftable Φ (block Φ T π μ) := by
  obtain ⟨θ,h,mom,eq⟩ := component_marked T π inv erg b₀ b₁ r₀ r₁ P Q
  obtain ⟨cuts,hP⟩ := h.cuts C
  have rig := h.th_main Q C mom (T.regular π inv D _ Q.ordinary.kill)
    b₀ b₁ r₀ r₁ (T.word π inv) (T.bounded π inv) (T.log_zero π) FR
    Q.ordinary hP (Q.project_surj 0) (fun x => (Q.first_ker x).mp)
  let _ := ExpChart.lieRing Q.ordinary.smooth
  let _ := ExpChart.lieAlgebra Q.ordinary.smooth
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  obtain ⟨z,hz,_⟩ := rig.1
  obtain ⟨f,hf⟩ := PaperI.limit_exists
  obtain ⟨A,hA,_⟩ := rig.2 z hz ⊤ (f.comp (⊤ : Submodule ℝ (ℕ → ℝ)).subtype)
    le_top (fun t a => hf t a) (fun _ _ => Submodule.mem_top)
  refine ⟨A.toLinearEquiv,fun x y => A.map_lie x y,fun x => ?_⟩
  have hx : x - P.pr 0 x ∈ series C 1 :=
    (P.first_ker _).mp ((P.project_zero _).mpr (by rw [map_sub,P.pr_pr,sub_self]))
  have hk := (h.first_kernel D C Q _).mpr hx
  rw [map_sub,map_sub,map_sub,sub_eq_zero] at hk
  rw [block,LinearMap.comp_apply,LinearMap.comp_apply,letter_reading,eq]
  exact congrArg (pack Q) ((hA x).trans hk)

end QINilpotent.PaperI.Moving
