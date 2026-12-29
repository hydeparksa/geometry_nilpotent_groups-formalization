module

public import QINilpotent.PaperII.SymbolComplexCap.Square

/-! Contraction by the highest covector lowers degree by one and preserves loss. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}

theorem pure_zeroC (K : ChamberC H ι) (μ δ : ι → ℝ) (n q : ℕ) :
    PureC K μ q δ (0 : Vec (Chain L n)) := by
  exact ⟨Submodule.zero_mem _,fun _ => by rw [map_zero,smul_zero]⟩

theorem PureC.add (a : PureC K μ q δ C') {B : Vec (Chain L n)} (b : PureC K μ q δ B) :
    PureC K μ q δ (C'+B) :=
  ⟨Submodule.add_mem _ a.deg b.deg,fun t => by rw [map_add,a.wt t,b.wt t,smul_add]⟩

theorem PureC.cap (a : PureC K μ (q+1) δ B') (h : K.Highest μ ρ) :
    PureC K μ q δ (con n (cov H ρ) B') := by
  by_cases z : con n (cov H ρ) B' = 0
  · rw [z]; exact pure_zeroC _ _ _ _ _
  obtain ⟨s,e,b⟩ := degree_con H a.deg (coord_cov H ρ) z
  have r : s = q := by omega
  subst s
  refine ⟨b,fun t => ?_⟩
  have v := action_cov h.wt t B'
  rw [a.wt t,map_smul] at v
  apply add_left_cancel (a := (μ t : ℂ) • con n (cov H ρ) B')
  rw [← v,← add_smul,← Complex.ofReal_add,← Pi.add_apply]
  have k : label (q+1) μ δ = μ + label q μ δ := by rw [label,label,succ_nsmul]; abel
  rw [k]

theorem PureC.insert (a : PureC K μ q δ C') (u : Eig K.hor μ v') (e : ρ v' = 1) :
    PureC K μ (q+1) δ (SymbolComplex.ins n (base i v') C') := by
  have m := letter_first K μ u (fun z => by rw [z,map_zero] at e; exact zero_ne_one e)
  rw [sub_self] at m
  have d := a.ins m
  rwa [zero_add δ,zero_add (1:ℕ),Nat.add_comm 1 q] at d

theorem pureC_induction (K : ChamberC H ι) (μ : ι → ℝ)
    {motive : Vec (Chain L n) → Prop} (C : Vec (Chain L n))
    (base : ∀ j δ B, PureC K μ j δ B → motive B) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (mul : ∀ t : ℂ, ∀ x, motive x → motive (t • x)) : motive C := by
  have a : C ∈ Submodule.span ℂ (pureSet K μ n) := by rw [pureC_span]; exact Submodule.mem_top
  induction a using Submodule.span_induction with
  | mem v p => obtain ⟨_,_,u⟩ := p; exact base _ _ _ u
  | zero => exact zero
  | add v w _ _ p q => exact add _ _ p q
  | smul t v _ p => exact mul _ _ p

end SymbolComplex

end QINilpotent.PaperII
