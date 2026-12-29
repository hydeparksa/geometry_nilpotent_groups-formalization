module

public import QINilpotent.PaperII.WallSpectrum.Resolution

/-! A weight attaining the exposing bound has its canonical representative on the wall. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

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
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

theorem supported {R : Set (T →ₗ[ℝ] ℝ)} (z : Exposes Z r R)
    (t : Torus (fullGroup H.horizontal) T) (g : PolarGroup (fullGroup H.horizontal))
    (h : Words e i c σ q) {u : classes H q n j}
    (hu : u ∈ weight ((representation g h n j).axis T) ν) (eq : ν Z = (j:ℝ)*r) :
    chain q (n+1) u.val ∈ part (leafSpace e i (faceSpace R)) (n+1) := by
  have limit := Face.weight_limit g h t z hu
  simp only [eq,sub_self,mul_zero,Real.exp_zero,one_smul] at limit
  have eq' := tendsto_nhds_unique tendsto_const_nhds limit
  have mp := projection_limit z t.toCommuting
  have act := Face.action_limit g h mp u
  rw [← eq'] at act
  rw [act]
  refine push_part (M := ⊤) ?_ ?_
  · exact fun x _ => lands H (extend_lift H mp) (Submodule.starProjection_apply_mem _) x
  · rw [part_top]
    trivial

omit [FiniteDimensional ℝ V] in
theorem chain_live (H : Stratified e D i c) {u : classes H q n j}
    (hu : u ≠ 0) : chain q (n+1) u.val ≠ 0 := by
  intro z
  apply hu
  apply evaluate_injective H q n j
  rw [map_zero]
  change Homology.pairing H n j (chain q (n+1) u.val) = 0
  rw [z,map_zero]

theorem Setting.class_level (d : Setting H Y μ α θ) (h : Words e i c σ q)
    {u : classes H q n j} (hu : u ∈ weight ((representation d.polar h n j).axis T) ν) :
    chain q (n+1) u.val ∈ level (step H μ α θ) (n+1) (value μ α θ j ν) := by
  let ρ := representation d.polar h n j
  have a := d.torus.le (coroot α).property
  have eq : ρ.act (axis μ α θ) u = Real.exp (value μ α θ j ν) • u := by
    rw [axis,← one_mul (flow _ _),← smul_mul_assoc,
      ρ.product (scalar_blocks H _ (Real.exp_pos _)) (d.closed.line a _),
      ρ.eigen d.closed a (mem_weight_rep.mp hu _),Face.scalar_class d.polar h (Real.exp_pos _),
      smul_smul,← Real.exp_natCast_mul,← Real.exp_add,value]
    ring_nf
  rw [eigen,step,← Face.action_limit d.polar h (subset_closure d.member),eq]
  exact map_smul (chain q (n+1)) _ _

theorem Setting.bound_class (d : Setting H Y μ α θ) (f : Frame H μ α θ p w)
    (h : Words e i c σ q) (z : Outside (fullGroup H.horizontal) Y {α} Z)
    {u : classes H q n j} (hu : u ∈ weight ((representation d.polar h n j).axis T) ν)
    (eq : ν Z = (j:ℝ) * μ Z) (ne : u ≠ 0) : value μ α θ j ν ≤ ∑ j, w j := by
  by_contra! hgt
  have hc := supported (d.exposes z) d.torus d.polar h hu eq
  have he := d.class_level h hu
  obtain ⟨W,_,hw,hm⟩ := f.full
  have m : chain q (n+1) u.val ∈ part (frame p ⊔ W) (n+1) := hm.symm ▸ hc
  exact chain_live H ne (f.positive.above hw f.neutral hgt m he)

end QINilpotent.PaperII.WallSpectrum
