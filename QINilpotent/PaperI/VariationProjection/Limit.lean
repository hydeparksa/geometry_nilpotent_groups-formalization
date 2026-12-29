module

public import QINilpotent.PaperI.VariationProjection.Span

/-! There is a single limiting linear projection on the free algebra. Its convergence also holds on moving arguments. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {a b d : ℚ} {x y z : V}
variable (hq : Realises H τ q) (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n)
    (large : Tendsto t atTop atTop)
omit [FiniteDimensional ℝ V]


theorem moving_limit {P : ℕ → L →ₗ[ℝ] Z}
    (h : ∀ a, ∃ d, Tendsto (fun n => P n a) atTop (𝓝 d)) :
    ∃ p : L →ₗ[ℝ] Z, ∀ {l : Filter ℕ}, l ≤ atTop → ∀ {v : ℕ → L} {x : L},
      Tendsto v l (𝓝 x) → Tendsto (fun n => P n (v n)) l (𝓝 (p x)) := by
  let b := finBasis ℝ L
  choose z hz using fun j => h (b j)
  let p := b.constr ℝ z
  have he (T : L →ₗ[ℝ] Z) (y : L) : T y = ∑ j, b.coord j y • T (b j) := by
    conv => lhs; rw [← b.sum_repr y,map_sum]
    simp only [map_smul]
    rfl
  refine ⟨p,?_⟩
  intro l hl v x hv
  simp only [he (P _) (v _),he p x]
  refine tendsto_finsetSum _ fun j _ =>
    (((b.coord j).continuous_of_finiteDimensional.tendsto x).comp hv).smul ?_
  simpa only [p,Basis.constr_basis] using (hz j).mono_left hl

structure Limit (r t : ℕ → ℝ) (p : L →ₗ[ℝ] Z) : Prop where
  leading : Realises H f.leading p
  moving : ∀ {l : Filter ℕ}, l ≤ atTop → ∀ {v : ℕ → L} {x : L},
    Tendsto v l (𝓝 x) → Tendsto (fun n => project U f q (r n) (t n) (v n)) l (𝓝 (p x))

include hq hr ht large in
theorem projection_limit [Fintype ι] : ∃ p, Limit U f q r t p := by
  let P (n : ℕ) := project U f q (r n) (t n)
  have hc (a : L) : ∃ d, Tendsto (fun n => P n a) atTop (𝓝 d) := by
    obtain ⟨d,h⟩ := convergent_submodule H P
      (fun x y z => ⟨_,projected U f q hq hr ht large x y z⟩) (H.layer_mem 2 a)
    exact ⟨d,by simpa only [P,project,LinearMap.smul_apply,LinearMap.comp_apply,
      H.layer_eq (H.layer_mem 2 a)] using h⟩
  obtain ⟨p,hp⟩ := moving_limit hc
  refine ⟨p,fun x y z => ?_,hp⟩
  exact tendsto_nhds_unique (hp le_rfl (tendsto_const_nhds (x := H.tensor.T x y z)))
    (projected U f q hq hr ht large x y z)

end QINilpotent.PaperI.Geometry.Variation
