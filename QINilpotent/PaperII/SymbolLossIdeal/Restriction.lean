module

public import QINilpotent.PaperII.SymbolLossIdeal.Axis

/-! A highest class which vanishes on the ideal in its own bidegree vanishes on all cycles in the ideal. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {P : Gauge H 1} {ℓ : Chain L 1 →ₗ[ℝ] ℂ}
  (g : Generated (fullGroup H.horizontal) Y μ)

noncomputable def idealCycles (H : Stratified e D i c) (d : Line Y μ) :=
  (boundaryMap H 1).ker ⊓ (cap (axis H d.α) 1).ker

include g

theorem gradedIdeal (d : Line Y μ) : Graded H μ (idealCycles H d) := by
  intro B h
  have t : boundaryMap H 1 B = 0 := h.1
  have k : cap (axis H d.α) 1 B = 0 := h.2
  constructor
  · have a := extend_dilation H (show (0:ℝ) < 2 by norm_num)
    obtain ⟨b,hb,u⟩ := scalar_blocks H 2 (by norm_num)
    rw [← u] at a
    have m : Realises H b (D.linear e 2) := a ▸ extend_realises H hb
    constructor
    · apply LinearMap.mem_ker.mpr
      rw [boundary_natural m,t,map_zero]
    apply LinearMap.mem_ker.mpr
    rw [cap_natural,axis_scale H d _ (by norm_num),cap_scale,k,smul_zero,map_zero]
  intro Z
  obtain ⟨_,m⟩ := toral_realises g Z
  constructor
  · apply LinearMap.mem_ker.mpr
    rw [boundary_natural m,t,map_zero]
  apply LinearMap.mem_ker.mpr
  rw [cap_natural,axis_normal g d,k,map_zero]

omit g in
theorem project_off (t : chainWeight e D j B₂) (z : j ≠ q) :
    R.project P B₂ = 0 := by
  suffices R.project P B₂ = R.cls 0 by rw [this,map_zero]
  apply congrArg R.cls
  apply Subtype.ext
  change P.P (cut H _ q B₂) = 0
  rw [cut_off H t z,map_zero]

theorem projected_boundary (R : Cohomology H 1 q M) (P : Gauge H 1) (B : Chain L 3) :
    R.project P (boundaryMap H 2 B) = 0 := by
  obtain ⟨f⟩ := frame g
  induction B using pure_induction f with
  | zero => rw [map_zero,map_zero]
  | add A B h k => rw [map_add,map_add,h,k,zero_add]
  | mul t B h => rw [map_smul,map_smul,h,smul_zero]
  | base j κ C b =>
    by_cases h : j = q
    · subst j
      have t := boundary_weight H b.1
      rw [R.project_on P (show boundaryMap H 2 C ∈ cycles e D 1 q from ⟨boundary_cycle H C,t⟩),
        R.kernel]
      exact boundaries_iff.mpr ⟨C,b.1,rfl⟩
    exact project_off (boundary_weight H b.1) h

theorem row_selection (k : R.Highest Y μ δ w) (p : Selector H μ 2 q δ) (B : Chain L 2) :
    w (R.project P (p.J B)) = w (R.project P B) := by
  obtain ⟨f⟩ := frame g
  induction B using pure_induction f with
  | zero => rw [map_zero]
  | add A B h k => rw [map_add,map_add,map_add,h,k,map_add,map_add]
  | mul t B h => rw [map_smul,map_smul,map_smul,h,map_smul,map_smul]
  | base j κ C b =>
    by_cases h : (q,δ) = (j,κ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [p.on _ b]
    rw [p.off h _ b,map_zero,map_zero]
    by_contra v
    have t : j = q := of_not_not fun z => v (by rw [project_off b.1 z,map_zero])
    have u : R.project P C ∈ weight (R.ρ.axis T) (label q μ κ) := by
      apply (loss_eigen g).mpr
      intro Z
      rw [← R.project_op P (normal_mem g Z),show pushChain (extend H (normal μ Z)) _ C = _
        from b.2 Z,map_smul]
    exact h (Prod.ext t.symm (same_loss g k u (Ne.symm v)))

theorem restriction (k : R.Highest Y μ δ w) (z : ¬ R.Restricted d δ w)
    (m : Cycle e B₂) (u : cap (axis H d.α) 1 B₂ = 0) : w (R.project P B₂) = 0 := by
  obtain ⟨f⟩ := frame g
  obtain ⟨p⟩ := select H μ 2 q δ
  have h := p.preserves _ (gradedIdeal g d) B₂ ⟨(cycle_iff H).mp m,u⟩
  have t := p.pure f B₂
  have b : p.J B₂ ∈ cycles e D 1 q := ⟨(cycle_iff H).mpr h.1,t.1⟩
  rw [← row_selection g k p,R.project_on P b]
  exact of_not_not fun v => z ⟨⟨_,b⟩,t,h.2,v⟩

end SymbolLoss

end QINilpotent.PaperII
