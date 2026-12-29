module

public import QINilpotent.PaperII.Face.Parity

/-! A horizontal line generates just that line. It carries no
positive-degree chain of weight at least two. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ L] in
theorem line_surjective (H : Stratified e D i c) (h : finrank ℝ V ≤ 1) :
    Function.Surjective i := by
  apply LinearMap.range_eq_top.mp
  apply H.eq_top (p:=LinearMap.range i) (fun v => ⟨v,rfl⟩)
  rintro v _ ⟨w,rfl⟩
  suffices e.ad (i v) (i w) = 0 by rw [this]; exact Submodule.zero_mem _
  by_cases z : v = 0
  · simp [z]
  obtain ⟨r,rfl⟩ : ∃ r : ℝ, r • v = w := by
    by_contra! p
    have d : LinearIndependent ℝ ![w,v] := linearIndependent_fin2.mpr ⟨z,p⟩
    have u := d.fintype_card_le_finrank
    rw [Fintype.card_fin] at u
    omega
  rw [map_smul,map_smul,ExpChart.ad_self H.smooth,smul_zero]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem first_form (H : Stratified e D i c) (h : Function.Surjective i) (α : Form L 1) :
    α.compContinuousLinearMap (D.linear e 2) = (2:ℝ) • α := by
  apply ContinuousAlternatingMap.ext
  intro v
  have eq : D.linear e 2 ∘ v = fun j => (2:ℝ) • v j := by
    funext j
    change D.linear e 2 (v j) = _
    obtain ⟨w,hw⟩ := h (v j)
    rw [← hw,H.linear_first (by norm_num : (0:ℝ) < 2)]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,eq,smul_apply]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] using!
    α.toAlternatingMap.map_smul_univ (fun _ => (2:ℝ)) v

theorem line_zero (H : Stratified e D i c) (h : finrank ℝ V ≤ 1) (hj : 2 ≤ j)
    {x : Chain L (n+1)} (a : chainWeight e D j x) : x = 0 := by
  have u := line_surjective H h
  cases n with
  | zero =>
    apply ContinuousLinearMap.ext
    intro α
    have d := a 2 (by norm_num) α
    rw [first_form H u,map_smul,smul_eq_mul,smul_eq_mul] at d
    have g : (2:ℝ) < 2^j := by
      simpa using (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)) (show 1 < j from hj)
    exact (mul_eq_mul_right_iff.mp d).resolve_left g.ne
  | succ n =>
    have d := (LinearMap.finrank_le_finrank_of_surjective u).trans h
    have hs : Subsingleton (Chain L (n+2)) :=
      (Module.finrank_zero_iff (R:=ℝ)).mp (by
        rw [chain_finrank,Nat.choose_eq_zero_of_lt (by omega)])
    exact hs.elim _ _

end QINilpotent.PaperII.Face
