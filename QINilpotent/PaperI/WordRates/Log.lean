module

public import QINilpotent.PaperI.WordRates.Linear

/-! The local and first-order hypotheses of the comparison follow from compact control. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {x : G → Ω → U} {O : Origins μ G}

theorem OnCompacts.short (h : OnCompacts μ x) : LocalGrowth μ wordCost (atWord H x) := by
  obtain ⟨B,hB,k⟩ := word_compact H
  have he : IsCompact (B^2) := by rw [pow_two]; exact hB.mul hB
  exact h.along (fun i : {w // wordCost w ≤ 2} => wordPoint H i.val) he fun i =>
    k _ (by norm_num) _ (by simpa using i.property)

theorem OnCompacts.first (h : OnCompacts μ x)
    (add : ∀ a b, x (a*b) =ᵐ[μ] fun ω => x a ω + x b (O.move a ω)) :
    Growth μ wordCost 1 (atWord H x) := by
  intro l
  exact pull_power H (u := MonoidHom.id G) continuous_id zero_le_one
    (fun _ => h.all l _) (h.word_power add l) fun _ _ _ _ => le_rfl

open Mark LieSubmodule

variable {M : Type*} [LieRing M] [LieAlgebra ℝ M] {N : LieIdeal ℝ M}
    (P : Piece N (second N) U) {y : G → Ω → M}

theorem log_path (h : OnCompacts μ y) (m : ∀ g, ∀ᵐ ω ∂μ, y g ω ∈ N)
    (law : ∀ a b, ∀ᵐ ω ∂μ, ProductAt N (y a ω) (y b (O.move a ω)) (y (a*b) ω)) :
    IntrinsicPath P (cuts H O) (atWord H y) := by
  refine ⟨fun _ => m _,cuts_law H O law,h.short H,?_⟩
  apply (h.linear P.p).first H (O := O)
  intro a b
  filter_upwards [m a,(O.mp a).quasiMeasurePreserving.ae (m b),law a b] with ω ha hb e
  have h₀ := e.two ha hb P.p (fun _ hu => P.kill _ (third_le N hu))
  rw [P.kill _ (lie_mem_lie ha hb),smul_zero,sub_eq_zero] at h₀
  exact h₀

end QINilpotent.PaperI.Geometry
