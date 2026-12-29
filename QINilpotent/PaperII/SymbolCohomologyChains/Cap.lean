module

public import QINilpotent.PaperII.SymbolCohomologyChains.Basic

/-! Contraction lowers Carnot degree and passes to cycles and boundaries of the ideal. -/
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

omit [FiniteDimensional ℝ V] in
theorem cap_degree (H : Stratified e D i c) (ρ : Dual ℂ (Vec V))
    (d : C ∈ degree e D (n+2) (q+1)) :
    capMap H ρ (n+1) C ∈ degree e D (n+1) q := by
  by_cases z : capMap H ρ (n+1) C = 0
  · rw [z]; exact Submodule.zero_mem _
  obtain ⟨j,s,t⟩ := degree_con H d (coord_cov H ρ) z
  rw [show j=q by omega] at t
  exact t

omit [FiniteDimensional ℝ V] in
theorem cap_domain (ρ : Dual ℂ (Vec V)) (d : C ∈ domain H 0 (n+1) (q+1)) :
    capMap H ρ (n+1) C ∈ domain H ρ n q := ⟨cap_degree H ρ d.1,con_square _ _⟩

theorem cap_cycles (ρ : Dual ℂ (Vec V)) (d : C ∈ cyclesC H 0 (n+1) (q+1)) :
    capMap H ρ (n+1) C ∈ cyclesC H ρ n q := by
  refine ⟨cap_domain ρ d.1,?_⟩
  have b := con_bd H ρ C
  rw [(in_cycles.mp d).2,map_zero,zero_add] at b
  exact b

theorem cap_boundaries (ρ : Dual ℂ (Vec V)) (d : C ∈ boundariesC H 0 (n+1) (q+1)) :
    capMap H ρ (n+1) C ∈ boundariesC H ρ n q := by
  obtain ⟨B,h,rfl⟩ := d
  exact ⟨_,Submodule.neg_mem _ (cap_domain ρ h),
    by rw [map_neg];exact (eq_neg_of_add_eq_zero_left (con_bd H ρ B)).symm⟩

omit [FiniteDimensional ℝ V]

theorem insert_degree (H : Stratified e D i c) (u : Vec V) (b : Z ∈ degree e D n q) :
    ins n (base i u) Z ∈ degree e D (n+1) (q+1) := by
  rw [add_comm q 1]
  exact degree_ins H (layer_first _ _ u) b

theorem insert_domain (u : Vec V) (b : B ∈ domain H ρ n q) :
    ins (n+1) (base i u) B ∈ domain H 0 (n+1) (q+1) := by
  rw [full_domain]
  exact insert_degree H _ b.1

theorem cap_insert (r : ρ u = 1) (b : B ∈ domain H ρ n q) :
    capMap H ρ (n+1) (ins (n+1) (base i u) B) = B :=
  con_ins_unit ((cov_inc H ρ u).trans r) b.2

theorem domain_sub (d : B ∈ domain H ρ n q) : B ∈ domain H 0 n q := by
  rw [full_domain];exact d.1

theorem cycles_sub (d : B ∈ cyclesC H ρ n q) : B ∈ cyclesC H 0 n q :=
  ⟨domain_sub d.1,d.2⟩

theorem boundaries_sub (d : B ∈ boundariesC H ρ n q) : B ∈ boundariesC H 0 n q := by
  obtain ⟨C,h,rfl⟩ := d
  exact ⟨_,domain_sub h,rfl⟩

end SymbolComplex.Cohom

end QINilpotent.PaperII
