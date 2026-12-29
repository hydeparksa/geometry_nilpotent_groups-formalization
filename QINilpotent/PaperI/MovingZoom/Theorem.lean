module

public import QINilpotent.PaperI.MovingZoom.Diagonal
public import QINilpotent.PaperI.MovingResult.Metric

/-! Paper I, §18. Every prescribed Pansu differential of a cone map is realised as a moving limit along a sequence, even if the cone was obtained over an arbitrary filter. -/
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


variable {P Q} (Φ : Identification P Q)

open TopologicalSpace

variable {B : L ≃ M} {z : P.Point} {Φ : Identification P Q}
    {I : Type*} {l : Filter I} [l.NeBot] {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {F : I → G → H} {A J : ℝ≥0} (h : Cone P Q l t F A J B)
    (diff : PansuAt Φ B z)

include ht h diff

universe w
variable {S : Set G} {T : Set H} {K : ℕ} (b₀ : IsCompact S) (b₁ : S ∈ 𝓝 (1 : G))
    (r₀ : IsCompact T) (r₁ : T ∈ 𝓝 (1 : H)) (qi : ∀ i, WordQI S T K (F i))

include b₀ b₁ r₀ r₁ qi

theorem PansuAt.moving_limit :
    ∃ (R : ℕ → ℝ) (i : ℕ → I), Tendsto R atTop atTop ∧
      PointwiseLimit Φ R (fun n => rebased (F (i n)) (Cocycle.arg P (t (i n)) z.log)) := by
  obtain ⟨u,hu⟩ := exists_dense_seq L
  obtain ⟨R,i,hr,test⟩ := diff.diagonal ht h u
  obtain ⟨a,_,_,cmp⟩ := comparison P Q b₀ b₁ r₀ r₁ K
  exact ⟨R,i,hr,pointwise_of_tests Φ hr (A := a)
    (fun n => (cmp _ (rebased_qi (qi (i n)) _)).upper) hu test⟩

theorem PansuAt.lifts (FR : Estimates.Heat.Input.{0,w}) : LiftsModulo Φ := by
  obtain ⟨R,i,hr,lim⟩ := diff.moving_limit ht h b₀ b₁ r₀ r₁ qi
  exact th_moving Φ b₀ b₁ r₀ r₁ hr (fun n => rebased_qi (qi (i n)) _) lim FR

end QINilpotent.PaperI.Moving
