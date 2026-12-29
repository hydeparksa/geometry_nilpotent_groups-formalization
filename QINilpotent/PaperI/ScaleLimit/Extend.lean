module

public import QINilpotent.PaperI.ScaleLimit.Words

/-! The local sections give a unique deterministic limit at each graded point. -/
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
variable (A : L →ₗ[ℝ] M) (b : F.LocallyBounded) (h : F.Sublinear Q e A)

def At (x : L) (a : M) := MomentLimit μ (atTop ×ˢ 𝓝 x)
  (fun z : ℕ × L => F.scaled P Q (dy z.1) z.2) a

include b h in
theorem limit_exists (x : L) : ∃ a : M, F.At P Q x a := by
  obtain ⟨f,w,η,cη,he⟩ := P.word_near x
  have t : Tendsto (fun z : ℕ × L => (dy z.1,z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (0,x)) :=
    (dy_small.comp tendsto_fst).prodMk_nhds tendsto_snd
  obtain ⟨a,ha⟩ := F.word_limit P Q A b h w tendsto_fst (cη.tendsto.comp t)
  refine ⟨a,ha.congr ?_⟩
  filter_upwards [t.eventually he] with z hz
  exact EventuallyEq.of_eq (congrArg (F.scaled P Q (dy z.1)) hz)

structure Limit (Φ : L → M) : Prop where
  atPoint : ∀ x, F.At P Q x (Φ x)

include b h in
theorem exists_limit : ∃ Φ, F.Limit P Q Φ := by
  choose Φ hΦ using F.limit_exists P Q A b h
  exact ⟨Φ,⟨hΦ⟩⟩

end Cocycle

end QINilpotent.PaperI.Scaling
