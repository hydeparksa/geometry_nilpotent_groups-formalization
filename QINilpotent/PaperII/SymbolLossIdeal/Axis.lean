module

public import QINilpotent.PaperII.SymbolLossIdeal.Square

/-! The highest horizontal covector is fixed by the normalised torus and by the lower triangular subgroup. -/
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

theorem first_transforms (h : U ∈ operators (fullGroup H.horizontal)) (x : L) :
    H.first (extend H U x) = U (H.first x) := by
  let S := (H.first.comp (extend H U).toLinearMap - U.toLinearMap.comp H.first).ker
  have eq (z : L) : z ∈ S ↔ H.first (extend H U z) = U (H.first z) :=
    LinearMap.mem_ker.trans sub_eq_zero
  have t := extend_lift H (subset_closure h)
  have p : S = ⊤ := by
    refine H.eq_top ?_ ?_
    · intro v
      rw [eq,show extend H U (i v) = i (U v) from t.first v,H.first_incl,H.first_incl]
    intro v y _
    rw [eq,show extend H U (e.ad (i v) y) = e.ad (i (U v)) (extend H U y) from
      t.generator v y,H.first_ad,H.first_ad,map_zero]
  exact (eq x).mp (p.symm ▸ Submodule.mem_top)

theorem top_axis (H : Stratified e D i c) (d : Line Y μ) :
    axis H d.α (i d.x) = 1 := by
  change d.α (H.first (i d.x)) = 1
  rw [H.first_incl,d.unit]

theorem top_letter (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ) :
    Letter H μ 0 0 (i d.x) := by
  simpa only [sub_self] using letter_of_weight g d.top

theorem axis_scale (H : Stratified e D i c) (d : Line Y μ) (r : ℝ) (hr : 0 < r) :
    (axis H d.α).comp (D.linear e r) = r^1 • axis H d.α := by
  apply ContinuousLinearMap.ext
  intro v
  change d.α (H.first (D.linear e r v)) = r^1 • d.α (H.first v)
  rw [H.first_scale hr,map_smul,pow_one]

theorem axis_normal (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ) (Z : T) :
    (axis H d.α).comp (toral H μ Z) = axis H d.α := by
  apply ContinuousLinearMap.ext
  intro x
  change d.α (H.first (extend H (normal μ Z) x)) = d.α (H.first x)
  rw [first_transforms (normal_mem g Z)]
  exact Complex.ofReal_injective (d.torus g Z _)

theorem axis_fixed (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (t : X ∈ lowering (fullGroup H.horizontal) Y) :
    (axis H d.α).comp (extend H (NormedSpace.exp X)) = axis H d.α := by
  apply ContinuousLinearMap.ext
  intro v
  change d.α (H.first (extend H (NormedSpace.exp X) v)) = d.α (H.first v)
  rw [first_transforms (g.closed.exp_mem (raising_le _ _ t)),d.fixed g t]

theorem cap_degree (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (p : Pure H μ (j+1) δ B) :
    Pure H μ j δ (cap (axis H d.α) n B) := by
  by_cases z : cap (axis H d.α) n B = 0
  · rw [z]
    exact (chains H μ δ j n).zero_mem
  obtain ⟨l,a,t⟩ := cap_weight H p.1 (axis_scale H d) z
  have k : j = l := by omega
  subst l
  refine ⟨t,fun Z => ?_⟩
  have m := cap_natural (toral H μ Z) (axis H d.α) B
  rw [axis_normal g d,p.2,map_smul] at m
  exact m.symm

theorem insert_degree (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (p : Pure H μ j δ C) : Pure H μ (j+1) δ (insertAt n (i d.x) C) := by
  simpa only [zero_add,Nat.add_comm 1 j] using p.insert (top_letter g d)

end SymbolLoss

end QINilpotent.PaperII
