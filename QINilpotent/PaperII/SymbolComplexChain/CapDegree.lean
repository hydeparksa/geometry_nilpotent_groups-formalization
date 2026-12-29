module

public import QINilpotent.PaperII.SymbolComplexChain.Degree

/-! A homogeneous covector lowers degree by exactly its own degree whenever contraction is nonzero. -/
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

def Coord (e : ExpChart G L) (D : Dilations G) (k : ℕ) (α : Dual ℂ (Vec L)) :=
  ∀ r : ℝ, 0 < r → ∀ x, α (base (D.linear e r).toLinearMap x) = r^k • α x

omit [IsTopologicalGroup G] in
theorem Coord.real (h : Coord e D k α) (l : ℂ →ₗ[ℝ] ℝ) (r : ℝ) (hr : 0 < r) :
    (l.comp (row α)).toContinuousLinearMap.comp (D.linear e r) =
      r^k • (l.comp (row α)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  have t := h r hr (inc x)
  rw [base_inc] at t
  exact (congrArg l t).trans (map_smul l _ _)

omit [FiniteDimensional ℝ V]

theorem degree_con (H : Stratified e D i c) (b : B' ∈ degree e D (n+1) j)
    (t : Coord e D k α) (h : con n α B' ≠ 0) :
    ∃ l, j = k+l ∧ con n α B' ∈ degree e D n l := by
  let S := if k ≤ j then realDegree e D n (j-k) else ⊥
  have u (l : ℂ →ₗ[ℝ] ℝ) : con n (co (l.comp (row α))) B' ∈ S.baseChange ℂ := by
    rw [con_co]
    refine mem_map ?_ b
    intro C c
    by_cases v : cap (l.comp (row α)).toContinuousLinearMap n C = 0
    · rw [v]
      exact S.zero_mem
    obtain ⟨s,a,r⟩ := cap_weight H (show chainWeight e D j C from c) (t.real l) v
    unfold S
    rw [ite_eq_left (show k ≤ j by omega),show j-k = s by omega]
    exact r
  have z : con n α B' ∈ S.baseChange ℂ := by
    rw [← co_decomp α,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply]
    exact Submodule.add_mem _ (u _) (Submodule.smul_mem _ _ (u _))
  unfold S at z
  split at z
  · exact ⟨j-k,by omega,z⟩
  rw [Submodule.baseChange_bot,Submodule.mem_bot] at z
  exact (h z).elim

omit [FiniteDimensional ℝ L] in
theorem coord_cov (H : Stratified e D i c) (ξ : Dual ℂ (Vec V)) : Coord e D 1 (cov H ξ) := by
  intro r a x
  have w : base H.first (base (D.linear e r).toLinearMap x) = r • base H.first x := by
    induction x using vec_induction with
    | real v => rw [base_inc,base_inc,base_inc,ContinuousLinearMap.coe_coe,H.first_scale a,map_smul]
    | add x y b d => rw [map_add,map_add,map_add,b,d,smul_add]
    | mul t x b => rw [map_smul,map_smul,map_smul,b,smul_comm]
  change ξ (base H.first (base (D.linear e r).toLinearMap x)) = r^1 • ξ (base H.first x)
  rw [w,pow_one,LinearMap.map_smul_of_tower]

end SymbolComplex

end QINilpotent.PaperII
