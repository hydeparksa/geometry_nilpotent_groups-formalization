module

public import QINilpotent.PaperII.RankString.Loss

/-! Every direction outside the highest line lies in the span of weight spaces of loss at least one, up to a highest component. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)
include d h

theorem horizontal_split (y : V) :
    i y ∈ band (lossMap H μ α) (Iic (-2)) ⊔ ℝ ∙ i x := by
  let M := fullGroup H.horizontal
  have b : y ∈ Submodule.span ℝ (vectors M μ (nodes M Y)) := by rw [h.words]; trivial
  have r {γ} (a : γ ∈ nodes M Y) : γ = α := by
    have e : γ ∈ positive M Y := a.1
    rwa [d.single,Set.mem_singleton_iff] at e
  induction b using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β,w⟩ := hy
    cases w with
    | start v =>
      obtain ⟨t,rfl⟩ := h.scalar v
      rw [map_smul]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
    | @lower ν y γ X w a l =>
      have q := w.nonneg (H := coroot α) fun β z => by rw [r z,coroot_value d.ne]; norm_num
      have m := root_shift l w.weight
      apply Submodule.mem_sup_left
      refine in_band ?_ (d.loss_first (mem_hSpace.mp m (coroot α)) μ)
      rw [mem_Iic,r a,LinearMap.add_apply,LinearMap.neg_apply,coroot_value d.ne]
      linarith
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem loss_split : ℝ ∙ i x ⊔ band (lossMap H μ α) (Iic (-2)) = ⊤ := by
  obtain ⟨_,m⟩ := d.loss_realised μ
  have s : FlagVolume.Stable e (ℝ ∙ i x) := by
    intro u a v b
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp a
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp b
    rw [map_smul e.ad,smul_apply,map_smul,ExpChart.ad_self H.smooth,smul_zero,smul_zero]
    exact Submodule.zero_mem _
  have f := stable_sup (S := Iic (-2)) m
    (fun r hr s hs => by rw [mem_Iic] at *; linarith)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (d.no_loss h)) s
  rw [sup_comm]
  apply top_unique
  rw [← H.total]
  exact iSup_le (stratum_le (d.horizontal_split h)
    (fun y z a => f _ (d.horizontal_split h y) z a))

end Data

end QINilpotent.PaperII.RankOne
