module

public import QINilpotent.PaperI.GradedComparison.Injective

/-! The upper inequality upgrades convergence to moving input points along any refinement of the sample filter. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {B : Set G} {T : Set H} {K : ℕ}
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
    (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G)) (h : IsCompact T) (h₁ : T ∈ 𝓝 (1 : H))
    (hf : ∀ᵐ ω ∂μ, WordQI B T K (F.map ω))

namespace Limit

include s b₁ h h₁ hf in
theorem varying {l : Filter (ℕ × Ω)} (hl : l ≤ samples μ)
    {g : ℕ × Ω → G} {x : L} (hg : Tendsto (fun z => P.normal z.1 (g z)) l (𝓝 x)) :
    Tendsto (fun z => Q.normal z.1 (F.map z.2 (g z))) l (𝓝 (Φ x)) := by
  let u (z : ℕ × Ω) := P.atScale z.1 x
  let v (z : ℕ × Ω) := F.map z.2 (u z)
  let w (z : ℕ × Ω) := F.map z.2 (g z)
  have hn := (sample_index μ).mono_left hl
  have a : Split.Negligible l Prod.fst B (fun z => (u z)⁻¹ * g z) := by
    apply P.negligible b₁ hn
    apply P.difference (u := u) (v := g) hn _ hg
    exact P.atScale_tendsto l Prod.fst x
  have c : Split.Negligible l Prod.fst T (fun z => (v z)⁻¹ * w z) := by
    apply a.transfer (mem_of_mem_nhds h₁) hn (K := K)
    filter_upwards [(sample_ae hf).filter_mono hl] with z hz
    exact hz.upper (u z) (g z)
  apply Q.follow hn (u := v) (v := w)
  · exact (s.pointwise x).mono_left hl
  · exact Q.vanish h hn c

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
