module

public import QINilpotent.PaperII.SymbolCohomologyQuotient.Tests

/-! At chain level the connecting map is the negative boundary after insertion. -/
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
variable {η : Dual ℂ (Vec V)} {m r : ℕ}


noncomputable def liftChain (i : V →ₗ[ℝ] L) (u : Vec V) (n : ℕ) :=
  ins (n+1) (base i u)

noncomputable def connect (H : Stratified e D i c) (u : Vec V) (n : ℕ) :=
  -((bd H (n+1)).comp (liftChain i u n))

noncomputable def correction (H : Stratified e D i c) (u : Vec V) (n : ℕ) :=
  (liftChain i u n).comp (bd H (n+1)) + (bd H (n+2)).comp (liftChain i u (n+1))

section
omit [FiniteDimensional ℝ V]

theorem connect_apply (H : Stratified e D i c) (u : Vec V) (B : Vec (Chain L (n+1))) :
    connect H u n B = -(bd H (n+1) (ins (n+1) (base i u) B)) := rfl

theorem correction_apply (H : Stratified e D i c) (u : Vec V) (C : Vec (Chain L (n+2))) :
    correction H u n C = ins (n+1) (base i u) (bd H (n+1) C) +
      bd H (n+2) (ins (n+2) (base i u) C) := rfl

theorem bd_correction (H : Stratified e D i c) (u : Vec V) (C : Vec (Chain L (n+2))) :
    bd H (n+1) (correction H u n C) = -(connect H u n (bd H (n+1) C)) := by
  rw [correction_apply,map_add,bd_bd,add_zero,connect_apply,neg_neg]

theorem difference_domain (s : ρ u = 1) (d : C ∈ domain H 0 (n+1) (q+1)) :
    C - ins (n+1) (base i u) (capMap H ρ (n+1) C) ∈ domain H ρ (n+1) (q+1) := by
  have t := cap_domain ρ d
  rw [in_domain]
  exact ⟨Submodule.sub_mem _ d.1 (insert_degree H _ t.1),
    by rw [map_sub,cap_insert s t,sub_self]⟩

end

variable (s : ρ u = 1)
include s

theorem correction_domain (d : C ∈ domain H ρ (n+1) q) :
    correction H u n C ∈ domain H ρ (n+1) (q+1) := by
  rw [correction_apply,in_domain]
  refine ⟨Submodule.add_mem _ (insert_degree H _ (degree_bd H d.1))
    (degree_bd H (insert_degree H _ d.1)),?_⟩
  have t := con_bd H ρ (ins (n+2) (base i u) C)
  rw [show con _ _ _ = C from cap_insert s d] at t
  rw [map_add,cap_insert s (bd_domain d),add_comm (bd H (n+1) C)]
  exact t

theorem connect_cycles (t : B ∈ cyclesC H ρ n q) : connect H u n B ∈ cyclesC H ρ n (q+1) := by
  rw [connect_apply]
  apply Submodule.neg_mem
  refine ⟨⟨degree_bd H (insert_degree H _ t.1.1),?_⟩,bd_bd H _⟩
  exact con_bd_ins H ((cov_inc H ρ u).trans s) t.1.2 t.2

theorem connect_boundaries (t : B ∈ boundariesC H ρ n q) :
    connect H u n B ∈ boundariesC H ρ n (q+1) := by
  obtain ⟨C,d,rfl⟩ := t
  exact ⟨_,Submodule.neg_mem _ (correction_domain s d),by rw [map_neg,bd_correction,neg_neg]⟩

omit s [FiniteDimensional ℝ V] in
theorem connect_pair (H : Stratified e D i c) (u : Vec V) (y : Vec L) :
    connect H u 0 (point y) = point (bracketC e (base i u) y) := by
  rw [connect_apply,← pair_ins,pair_bd,neg_neg]

end SymbolComplex.Cohom

end QINilpotent.PaperII
