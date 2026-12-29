module

public import QINilpotent.PaperII.SymbolComplexRelation.Theorem

/-! Homogeneous chain groups of the horizontal hyperplane ideal, including the zero covector. -/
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

noncomputable abbrev capMap (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n : ℕ) :=
  con n (cov H ρ)

noncomputable abbrev domain (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  degree e D (n+1) q ⊓ (capMap H ρ n).ker

noncomputable abbrev cyclesC (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  domain H ρ n q ⊓ (bd H n).ker

noncomputable abbrev boundariesC (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :=
  (domain H ρ (n+1) q).map (bd H (n+1))

section
omit [FiniteDimensional ℝ V]

theorem in_domain : B ∈ domain H ρ n q ↔
    B ∈ degree e D (n+1) q ∧ capMap H ρ n B = 0 := Iff.rfl

theorem in_cycles : B ∈ cyclesC H ρ n q ↔ B ∈ domain H ρ n q ∧ bd H n B = 0 := Iff.rfl

end

theorem bd_domain (a : C ∈ domain H ρ (n+1) q) : bd H (n+1) C ∈ domain H ρ n q := by
  obtain ⟨d,t⟩ := in_domain.mp a
  refine ⟨degree_bd H d,?_⟩
  have f := con_bd H ρ C
  rw [show con _ _ C = 0 from t,map_zero,add_zero] at f
  exact f

theorem bd_cycle (a : C ∈ domain H ρ (n+1) q) : bd H (n+1) C ∈ cyclesC H ρ n q :=
  ⟨bd_domain a,bd_bd H C⟩

theorem square_zero (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    boundariesC H ρ n q ≤ cyclesC H ρ n q := by
  rintro _ ⟨C,d,rfl⟩
  exact bd_cycle d

omit [FiniteDimensional ℝ V]

theorem cap_zero (H : Stratified e D i c) (n : ℕ) : capMap H 0 n = 0 := by
  rw [capMap,cov,map_zero,map_zero]

theorem full_domain (H : Stratified e D i c) (n q : ℕ) :
    domain H 0 n q = degree e D (n+1) q := by
  rw [domain,cap_zero,LinearMap.ker_zero,inf_top_eq]

theorem ideal_cycles :
    B ∈ cyclesC H ρ n q ↔ B ∈ (cycles e D n q).baseChange ℂ ∧ capMap H ρ n B = 0 := by
  rw [in_cycles,in_domain,cycle_iffC H]
  tauto

theorem full_cycles (H : Stratified e D i c) (n q : ℕ) :
    cyclesC H 0 n q = (cycles e D n q).baseChange ℂ := by
  ext B
  rw [ideal_cycles,cap_zero,LinearMap.zero_apply,eq_self,and_true]

theorem full_boundaries (H : Stratified e D i c) (n q : ℕ) :
    boundariesC H 0 n q = (boundaries H n q).baseChange ℂ := by
  rw [boundariesC,full_domain]
  apply le_antisymm
  · rintro _ ⟨C,d,rfl⟩
    exact mem_map (f := boundaryMap H (n+1))
      (fun _ x => boundaries_iff.mpr ⟨_,x,rfl⟩) d
  intro B t
  obtain ⟨x,u,r⟩ := boundaries_iff.mp (mem_base.mp t).1
  obtain ⟨y,v,s⟩ := boundaries_iff.mp (mem_base.mp t).2
  refine ⟨inc x + Complex.I • inc y,Submodule.add_mem _ (mem_inc.mpr u)
    (Submodule.smul_mem _ _ (mem_inc.mpr v)),?_⟩
  rw [bd,map_add,map_smul,base_inc,base_inc,r,s,expansion]

end SymbolComplex.Cohom

end QINilpotent.PaperII
