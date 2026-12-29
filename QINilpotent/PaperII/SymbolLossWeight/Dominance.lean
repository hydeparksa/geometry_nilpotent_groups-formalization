module

public import QINilpotent.PaperII.SymbolLossWeight.Ascent

/-! Dominance and the exclusion of a trivial module of greater degree and smaller loss. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {g : Generated (fullGroup H.horizontal) Y μ}

theorem Peak.nonneg (g : Generated (fullGroup H.horizontal) Y μ) (k : Peak R Y μ δ r)
    (a : α ∈ positive (fullGroup H.horizontal) Y) :
    0 ≤ label q μ δ (sharp T α) := by
  obtain ⟨X,x,n⟩ := mem_adjointWeights.mp a.2
  have t := R.ρ.d_br g.closed (adj_alg g.closed g.polar x.1) x.1
  rw [g.torus.root_commutator g.closed g.polar x,map_smul] at t
  have f := DFunLike.congr_fun t.symm r
  change R.ρ.d (X†) (R.ρ.d X r) - R.ρ.d X (R.ρ.d (X†) r) =
    frob X X • R.ρ.d (sharp T α).val r at f
  have h := g.torus.adj_root g.closed g.polar x
  rw [neg_neg] at h
  rw [k.killed _ (mem_raising a.1 h),map_zero,sub_zero,mem_weight_rep.mp k.wt,smul_smul,
    R.ρ.d_adj] at f
  have e : ‖R.ρ.d X r‖^2 = frob X X * label q μ δ (sharp T α) * ‖r‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_right,f,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left (e ▸ sq_nonneg ‖R.ρ.d X r‖)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr k.active.ne))) (frob_pos n)

theorem has_mark (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (a : NontrivialOn R r) : ∃ α ∈ nodes (fullGroup H.horizontal) Y, 0 < μ (sharp T α) := by
  by_contra! h
  have t : Orbit.cyclic (fullGroup H.horizontal) (hSpace T μ) ≤ hSpace T μ := by
    refine simple_suffices g.toChamber g.highest le_rfl ?_
    intro α m X x v z
    rw [g.kill g.highest m.1 (fun u => (h α m).not_gt u.2) x z]
    exact Submodule.zero_mem _
  rw [g.spans] at t
  have s (v : V) : d.α v • d.x = v := d.scalar (t Submodule.mem_top)
  have f (X : V →L[ℝ] V) : X = d.α (X d.x) • 1 := by
    apply ContinuousLinearMap.ext
    intro v
    conv => lhs; rw [← s v,map_smul,← s (X d.x),smul_comm,s v]
    rfl
  have z : derived (alg (fullGroup H.horizontal)) = ⊥ := by
    apply eq_bot_iff.mpr
    refine derived_le ?_
    intro X _ Z _
    rw [Submodule.mem_bot,br_eq,f X,f Z,smul_mul_assoc,smul_mul_assoc,
      one_mul,one_mul,smul_comm,sub_self]
  obtain ⟨X,x,y⟩ := a
  rw [z,Submodule.mem_bot] at x
  exact y (by rw [x,map_zero];rfl)

theorem Peak.higher (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)
    (k : Peak R Y μ δ r) {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [FiniteDimensional ℝ N] {Q : Cohomology H 1 j N} {v : N}
    (l : q < j) (c : δ - κ ∈ cone H Y)
    (h : v ∈ weight (Q.ρ.axis T) (label j μ κ)) (n : v ≠ 0) : NontrivialOn Q v := by
  have sub {α : T →ₗ[ℝ] ℝ} (a : α ∈ positive (fullGroup H.horizontal) Y) :
      (sharp T α).val ∈ derived (alg (fullGroup H.horizontal)) := by
    obtain ⟨_,x,b⟩ := mem_adjointWeights.mp a.2
    exact sharp_derived g.torus g.closed g.polar x b
  have p := sub_pos.mpr (Nat.cast_lt (α := ℝ) |>.mpr l)
  have e : ∃ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) ∧ 0 < label j μ κ Z := by
    by_cases b : δ-κ = 0
    · obtain ⟨α,a,t⟩ := has_mark g d k.active
      rw [sub_eq_zero.mp b] at k
      refine ⟨_,sub a.1,?_⟩
      have u := k.nonneg g a.1
      rw [label_apply] at u ⊢
      linarith [mul_pos p t]
    have w : ∀ ⦃β⦄, β ∈ cone H Y →
        (sharp T β).val ∈ derived (alg (fullGroup H.horizontal)) ∧
        0 ≤ μ (sharp T β) ∧ 0 ≤ label q μ δ (sharp T β) := by
      intro β s
      induction s using AddSubmonoid.closure_induction with
      | zero => simp
      | mem α a => exact ⟨sub a.1,g.nonneg g.highest a.1,k.nonneg g a.1⟩
      | add α β _ _ x y =>
        rw [map_add,Submodule.coe_add,map_add,map_add]
        exact ⟨Submodule.add_mem _ x.1 y.1,add_nonneg x.2.1 y.2.1,add_nonneg x.2.2 y.2.2⟩
    obtain ⟨z,t,u⟩ := w c
    refine ⟨_,z,?_⟩
    have m := sharp_pos b
    rw [LinearMap.sub_apply] at m
    rw [label_apply] at u ⊢
    linarith [mul_nonneg p.le t]
  obtain ⟨Z,z,m⟩ := e
  exact NontrivialOn.of_positive Q h n z m

end SymbolLoss

end QINilpotent.PaperII
