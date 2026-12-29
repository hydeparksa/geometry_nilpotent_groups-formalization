module

public import QINilpotent.PaperII.SymbolCohomologyChains.Antisymmetry
public import QINilpotent.PaperII.SymbolCohomologyChains.Cap

/-! The contraction kernel is precisely the exterior power of the covector kernel. -/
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

noncomputable def exterior (α : Dual ℂ (Vec L)) : (n : ℕ) → Submodule ℂ (Vec (Chain L n))
  | 0 => ⊤
  | n+1 => Submodule.span ℂ {z | ∃ y ∈ α.ker, ∃ C ∈ exterior α n, ins n y C = z}

theorem insert_mem (d : α x = 0) (t : Z ∈ exterior α n) :
    ins n x Z ∈ exterior α (n+1) := by
  rw [exterior]
  exact Submodule.subset_span ⟨x,d,Z,t,rfl⟩

theorem exterior_le (α : Dual ℂ (Vec L)) (n : ℕ) : exterior α (n+1) ≤ (con n α).ker := by
  induction n with
  | zero =>
    rw [exterior]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,v,C,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [con_zero,LinearMap.mem_ker.mp v,zero_smul]
  | succ n ih =>
    rw [exterior]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,v,C,t,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [eq_sub_of_add_eq (con_ins α y C),LinearMap.mem_ker.mp v,
      zero_smul,LinearMap.mem_ker.mp (ih t),map_zero,sub_zero]

theorem remove_mem (r : α x = 1) (B : Vec (Chain L (n+1))) : remove α x n B ∈ exterior α (n+1) := by
  induction n with
  | zero =>
    suffices (exterior α 1).comap (remove α x 0) = ⊤ from
      show B ∈ (exterior α 1).comap (remove α x 0) by rw [this]; trivial
    apply ins_top
    intro y C
    rw [Submodule.mem_comap,remove_zero]
    exact insert_mem (by rw [map_sub,map_smul,r,smul_eq_mul,mul_one,sub_self]) (by rw [exterior];trivial)
  | succ n ih =>
    suffices (exterior α (n+2)).comap (remove α x (n+1)) = ⊤ from
      show B ∈ (exterior α (n+2)).comap (remove α x (n+1)) by rw [this];trivial
    apply ins_top
    intro y C
    rw [Submodule.mem_comap,remove_succ]
    exact insert_mem (by rw [map_sub,map_smul,r,smul_eq_mul,mul_one,sub_self]) (ih _)

theorem exterior_eq (α : Dual ℂ (Vec L)) (n : ℕ) : exterior α (n+1) = (con n α).ker := by
  refine le_antisymm (exterior_le α n) ?_
  by_cases z : α = 0
  · subst α
    rw [map_zero,LinearMap.ker_zero]
    apply top_le_iff.mpr
    induction n with
    | zero =>
      apply ins_top
      exact fun _ _ => insert_mem rfl (by rw [exterior];trivial)
    | succ n ih =>
      apply ins_top
      exact fun _ _ => insert_mem rfl (by rw [ih];trivial)
  obtain ⟨v,u⟩ := DFunLike.ne_iff.mp z
  have t : α ((α v)⁻¹ • v) = 1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ u]
  intro B b
  have l := remove_mem t B
  rwa [remove_apply,LinearMap.mem_ker.mp b,map_zero,sub_zero] at l

omit [FiniteDimensional ℝ V] in
theorem domain_eq (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (n q : ℕ) :
    domain H ρ n q = degree e D (n+1) q ⊓ exterior (cov H ρ) (n+1) := by
  rw [exterior_eq]

end SymbolComplex.Cohom

end QINilpotent.PaperII
