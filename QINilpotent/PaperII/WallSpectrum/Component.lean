module

public import QINilpotent.PaperII.WallSpectrum.Retraction

/-! A Carnot component of a cycle inherits the eigenvalue of the class. -/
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
    {C : cyclesOn H N (n+1)}
    {g : PolarGroup (fullGroup H.horizontal)} {h : Words e i c σ q}

omit [FiniteDimensional ℝ V] in
theorem cycleOn_cycle (C : cyclesOn H N (n+1)) : Cycle e C.val :=
  (cycle_iff H).mpr (closed_succ.mp C.property.2)

noncomputable def component (h : Words e i c σ q) (j : ℕ) (C : cyclesOn H N (n+1)) :=
  classOf H (h.surjective H) n j ⟨_,Euler.piece_cycle H j (cycleOn_cycle C)⟩

theorem component_ne (h : Words e i c σ q) (C : cyclesOn H N (n+1))
    (nz : C.val ∉ LinearMap.range (boundaryMap H (n+1))) : ∃ j, component h j C ≠ 0 := by
  obtain ⟨j,hj⟩ := homogeneous_part H nz
  exact ⟨j,mt (class_zero H (h.surjective H) _).mp hj⟩

theorem component_act (g : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (j : ℕ) (C : cyclesOn H N (n+1)) (mx : X ∈ operators (fullGroup H.horizontal))
    (hb : pushChain (extend H X) _ C.val + (-r) • C.val ∈ boundsOn H N (n+1)) :
    (representation g h n j).act X (component h j C) = r • component h j C := by
  obtain ⟨a,ma,rfl⟩ := mx
  let m := extend_realises H ma
  let E : cycles e D n j := ⟨_,Euler.piece_cycle H j (cycleOn_cycle C)⟩
  change _ = r • classOf H (h.surjective H) _ _ E
  rw [component,← class_equivariant g h m]
  apply evaluate_injective H q n j
  rw [class_eval,map_smul,class_eval]
  apply LinearMap.ext
  intro b
  let A := extend H (operator a)
  change C.val (project H _ j (b.val.compContinuousLinearMap A)) =
    r • C.val (project H _ j b.val)
  rw [project_pure H (weight_pull m b.property.2),ite_eq_left rfl,
    project_pure H b.property.2,ite_eq_left rfl]
  obtain ⟨B,_,eq⟩ := hb
  have t := DFunLike.congr_fun eq b.val
  rw [boundary_apply,show ce e b.val = 0 from b.property.1,map_zero,add_apply,
    smul_apply,neg_smul,← sub_eq_add_neg] at t
  exact sub_eq_zero.mp t.symm

end QINilpotent.PaperII.WallSpectrum
