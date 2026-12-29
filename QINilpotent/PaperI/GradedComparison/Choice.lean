module

public import QINilpotent.PaperI.GradedComparison.Vary

/-! Coarse preimages have bounded scaled logarithms and converge to the requested point after applying the maps. -/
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

include hf in
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]
    [IsTopologicalGroup H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem preimages (Y : ℕ → H) :
    ∃ g : ℕ × Ω → G, ∀ᶠ z in samples μ, (Y z.1)⁻¹ * F.map z.2 (g z) ∈ T^K := by
  classical
  have a (z : ℕ × Ω) : ∃ g, WordQI B T K (F.map z.2) →
      (Y z.1)⁻¹ * F.map z.2 g ∈ T^K := by
    by_cases hz : WordQI B T K (F.map z.2)
    · obtain ⟨g,hg⟩ := hz.onto (Y z.1)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun v => (hz v).elim⟩
  choose g hg using a
  exact ⟨g,(sample_ae hf).mono hg⟩

include h h₁ in
omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem near {y : M} {g : ℕ × Ω → G}
    (hg : ∀ᶠ z in samples μ, (Q.atScale z.1 y)⁻¹ * F.map z.2 (g z) ∈ T^K) :
    Tendsto (fun z => Q.normal z.1 (F.map z.2 (g z))) (samples μ) (𝓝 y) := by
  let v (z : ℕ × Ω) := F.map z.2 (g z)
  let u (z : ℕ × Ω) := Q.atScale z.1 y
  have hn := sample_index μ
  have a : Split.Negligible (samples μ) Prod.fst T (fun z => (u z)⁻¹ * v z) :=
    Split.Negligible.of_bounded (mem_of_mem_nhds h₁) hn hg
  apply Q.follow hn (u := u) (v := v)
  · exact Q.atScale_tendsto _ _ _
  · exact Q.vanish h hn a

include b b₁ h₁ hf in
omit [IsProbabilityMeasure μ] in
theorem bounded (P : Split C) {y : M} {g : ℕ × Ω → G}
    (hg : ∀ᶠ z in samples μ, (Q.atScale z.1 y)⁻¹ * F.map z.2 (g z) ∈ T^K) :
    ∃ R : Set L, IsCompact R ∧ ∀ᶠ z in samples μ, P.normal z.1 (g z) ∈ R := by
  obtain ⟨j,hj⟩ := Q.point_short h₁ y
  obtain ⟨R,hR,hr⟩ := P.compact_ball b (K*(j+K+1))
  refine ⟨R,hR,?_⟩
  filter_upwards [hg,sample_ae hf,(sample_index μ).eventually hj] with z hz hz' hi
  exact hr _ _ (hz'.preimage_bound (mem_of_mem_nhds b₁) hi hz)

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
