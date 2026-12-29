module

public import QINilpotent.PaperII.SymbolComplexOrder.Word
public import QINilpotent.PaperII.SymbolComplexGrading.Lift

/-! Every horizontal gap is a non-negative integral combination of positive roots. -/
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
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace ChamberC
variable {β γ : ι → ℝ}

theorem at_weight (a : Absolute H) (t : K.Maximal μ) (u : Eig K.hor μ u') (n : u' ≠ 0)
    (w : Eig K.hor θ v') (S : Submodule ℂ (Vec V)) (d : ∀ z, Tagged K μ u' θ z → z ∈ S) :
    v' ∈ S := by
  obtain ⟨f⟩ := K.diagonal.frame
  exact f.homogeneous (Tagged K μ u') (words_span a t u n) (fun _ _ h => h.eig u) w S d

theorem Highest.at_weight (h : K.Highest μ ρ) (a : Absolute H)
    (u : Eig K.hor μ u') (v : ρ u' = 1) (w : Eig K.hor θ v') (S : Submodule ℂ (Vec V))
    (d : ∀ z, Tagged K μ u' θ z → z ∈ S) : v' ∈ S :=
  ChamberC.at_weight a (h.maximal a) u (fun e => zero_ne_one (by rwa [e,map_zero] at v)) w S d

theorem Highest.gaps_le (h : K.Highest μ ρ) (a : Absolute H) : K.gaps μ ≤ K.cone := by
  refine AddSubmonoid.closure_le.mpr ?_
  rintro _ ⟨σ,⟨v,n,e⟩,rfl⟩
  obtain ⟨x,u,t⟩ := h.unit
  by_contra b
  exact n (h.at_weight a u t e ⊥ fun _ m => (b m.loss).elim)

/-- The Cartan weight with the indicated loss occurs on homology. Equivalently a cycle of
this weight pairs nontrivially with a cohomology class. -/
def Occurs (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  ∃ B, PureC K μ q δ B ∧ bd H n B = 0 ∧ B ∉ (boundaries H n q).baseChange ℂ

def NoHigher (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃κ⦄, δ-κ ∈ K.cone → ¬ K.Occurs μ n j κ

theorem NoHigher.small (m : K.NoHigher μ n q δ) (a : Absolute H) (h : K.Highest μ ρ) :
    NoHigherC K μ n q δ := by
  intro j u κ t B d l
  exact of_not_not fun v => m u (h.gaps_le a t) ⟨_,d,l,v⟩

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
