module

public import QINilpotent.PaperII.SymbolComplexAction.Bilinear

/-! Equivariance of the grading, boundary, gauge, first layer and cohomology class. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}

noncomputable abbrev algebraC (G₀ : Subgroup (V ≃ₗ[ℝ] V)) :=
  (alg G₀).baseChange ℂ

noncomputable abbrev semisimpleC (G₀ : Subgroup (V ≃ₗ[ℝ] V)) :=
  (derived (alg G₀)).baseChange ℂ

theorem mem_algebra (g : ClosedGroup G₀) (h : X' ∈ semisimpleC G₀) : X' ∈ algebraC G₀ :=
  mem_base.mpr ⟨(closed_alg g).ideal.le (mem_base.mp h).1,(closed_alg g).ideal.le (mem_base.mp h).2⟩

noncomputable abbrev dv (H : Stratified e D i c) := (diffV (fullGroup H.horizontal)).dc
noncomputable abbrev dl (H : Stratified e D i c) := (diffL H).dc
noncomputable abbrev dc (H : Stratified e D i c) (n : ℕ) := (diffC H n).dc
noncomputable abbrev dm (R : Cohomology H n q M) := (diffM (closed_full H) R.ρ).dc

theorem dv_inc (H : Stratified e D i c) (X : V →L[ℝ] V) : dv H (inc X) = base X.toLinearMap :=
  (diffV (fullGroup H.horizontal)).dc_inc X

variable (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
include m

theorem action_i (x : Vec V) : base i (dv H X' x) = dl H X' (base i x) := by
  refine (diffV _).natural (diffL H) (closed_full H) i ?_ m x
  rintro _ ⟨a,r,rfl⟩ v
  exact ((lifts (extend_realises H r)).first v).symm

theorem action_first (x : Vec L) : base H.first (dl H X' x) = dv H X' (base H.first x) := by
  refine (diffL H).natural (diffV _) (closed_full H) H.first ?_ m x
  rintro _ ⟨a,r,rfl⟩ v
  have t := lifts (extend_realises H r)
  induction v using H.layer_induction with
  | zero => simp
  | add x y b c => rw [map_add,map_add,map_add,map_add,b,c]
  | mem j x h =>
    by_cases v : j = 0
    · subst j
      rw [stratum] at h
      obtain ⟨u,rfl⟩ := h
      change H.first ((extend H (operator a)).toLinearMap (i u)) = _
      rw [t.first,H.first_incl,H.first_incl]
      rfl
    exact (Frame.vertical H v (t.graded j _ h)).trans (by rw [Frame.vertical H v h,map_zero])

theorem action_bd (B : Vec (Chain L (n+1))) :
    bd H n (dc H (n+1) X' B) = dc H n X' (bd H n B) := by
  refine (diffC H _).natural (diffC H _) (closed_full H) (boundaryMap H n) ?_ m B
  rintro _ ⟨a,r,rfl⟩ x
  exact boundary_natural (extend_realises H r) x

theorem action_cut (C : Vec (Chain L n)) (j : ℕ) :
    base (cut H n j) (dc H n X' C) = dc H n X' (base (cut H n j) C) := by
  refine (diffC H _).natural (diffC H _) (closed_full H) (cut H n j) ?_ m C
  rintro _ ⟨a,r,rfl⟩ x
  exact cut_natural (extend_realises H r) x j

theorem action_gauge (P : Gauge H n) (B : Vec (Chain L (n+1))) :
    base P.P (dc H _ X' B) = dc H _ X' (base P.P B) := by
  refine (diffC H _).natural (diffC H _) (closed_full H) P.P ?_ m B
  rintro _ ⟨a,r,rfl⟩ x
  exact P.comm (extend_realises H r) x

theorem action_project (R : Cohomology H n q M) (P : Gauge H n) (B : Vec (Chain L (n+1))) :
    base (R.project P) (dc H _ X' B) = dm R X' (base (R.project P) B) :=
  (diffC H _).natural (diffM _ _) (closed_full H) (R.project P) (fun _ x => R.project_op P x) m B

end SymbolComplex

end QINilpotent.PaperII
