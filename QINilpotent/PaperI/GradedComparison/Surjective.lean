module

public import QINilpotent.PaperI.GradedComparison.Choice

/-! Pass to a cluster point of the scaled preimages. The limit at moving points proves surjectivity. -/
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

include s b b₁ h h₁ hf

theorem surjective : Function.Surjective Φ := by
  intro y
  obtain ⟨g,hg⟩ := preimages hf (fun n => Q.atScale n y)
  have he := near h h₁ hg
  obtain ⟨R,hR,hr⟩ := bounded b b₁ h₁ hf P hg
  obtain ⟨x,_,hx⟩ := hR.exists_mapClusterPt (u := fun z : ℕ × Ω => P.normal z.1 (g z))
    (f := samples μ) (le_principal_iff.mpr hr)
  obtain ⟨U,hu,ht⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have hh := s.varying b₁ h h₁ hf hu (g := g) ht
  exact ⟨x,tendsto_nhds_unique hh (he.mono_left hu)⟩

theorem bijective : Function.Bijective Φ :=
  ⟨s.injective b b₁ h₁ hf,s.surjective b b₁ h h₁ hf⟩

theorem dimension : finrank ℝ L = finrank ℝ M :=
  (LinearEquiv.ofBijective s.linear.toLinearMap (s.bijective b b₁ h h₁ hf)).finrank_eq

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
