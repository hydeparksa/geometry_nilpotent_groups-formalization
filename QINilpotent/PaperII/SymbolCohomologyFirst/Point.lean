module

public import QINilpotent.PaperII.SymbolCohomologyLong.Injective
public import QINilpotent.PaperII.SymbolPresentationChains.Triple

/-! The first Carnot projection on one-chains is the horizontal projection. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}

noncomputable def points (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] : Vec L ≃ₗ[ℂ] Vec (Chain L 1) :=
  LinearEquiv.ofBijective point ⟨LinearMap.ker_eq_bot.mp
    (eq_bot_iff.mpr (fun _ z => (Submodule.mem_bot ℂ).mpr (Presentation.point_inj z))),point_onto⟩

theorem points_apply (x : Vec L) : (points L).symm (point x) = x :=
  (points L).symm_apply_apply _

omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L] in
theorem horizontal_base (H : Stratified e D i c) (a : x ∈ layer e i 0) :
    base i (base H.first x) = x := by
  rw [← LinearMap.comp_apply,← base_comp,base_fix]
  have h (y : L) (t : y ∈ stratum e i 0) : (i.comp H.first) y = y := by
    rw [stratum] at t
    obtain ⟨u,rfl⟩ := t
    rw [LinearMap.comp_apply,H.first_incl]
  exact ⟨h _ (mem_base.mp a).1,h _ (mem_base.mp a).2⟩

theorem cut_point (H : Stratified e D i c) (x : Vec L) :
    base (cut H 1 1) (point x) = point (base i (base H.first x)) := by
  have t : x ∈ ⨆ j, layer e i j := by rw [layer_span H];trivial
  induction t using Submodule.iSup_induction' _ with
  | zero => simp
  | add v w _ _ p q => rw [map_add,map_add,p,q,map_add,map_add,map_add]
  | mem j x h =>
    by_cases v : j = 0
    · subst j
      rw [horizontal_base H h]
      exact (degree_cut H).mp (point_degree H h)
    rw [cut_offC H (point_degree H h) (by omega),layer_vertical H v h,map_zero,map_zero]

theorem horizontal_point (H : Stratified e D i c) {A : Vec (Chain L 1)} (t : A ∈ degree e D 1 1) :
    ∃ v, point (base i v) = A := by
  obtain ⟨x,rfl⟩ := point_onto A
  exact ⟨_,(cut_point H x).symm.trans ((degree_cut H).mp t)⟩

theorem top_cycle (H : Stratified e D i c) (d : ρ u = 0) :
    point (base i u) ∈ cyclesC H ρ 0 1 := by
  refine ⟨⟨point_degree H (layer_first _ _ u),?_⟩,bd_one H _⟩
  change con _ _ _ = 0
  rw [point_con,cov_inc,d,zero_smul]

theorem cap_point (s : ρ u = 1) (H : Stratified e D i c)
    (t : con 0 (cov H ρ) (point x) = 0) : cov H ρ x = 0 := by
  rw [point_con] at t
  refine (smul_eq_zero.mp t).resolve_right (fun k => ?_)
  have d := point_eq (base i u)
  rw [k,map_zero] at d
  have z := cov_inc H ρ u
  rw [Presentation.point_inj d,map_zero,s] at z
  exact zero_ne_one z

end SymbolComplex.Cohom

end QINilpotent.PaperII
