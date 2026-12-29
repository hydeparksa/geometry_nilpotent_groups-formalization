module

public import QINilpotent.PaperII.SymbolComplexTest.Witness

/-! From a highest characteristic pair to a highest cohomology class. Either cohomological test rules out the pair. -/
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
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {T : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T} {μ₀ : T →ₗ[ℝ] ℝ}
    {f : SymbolTest.Frame H Y₀ μ₀} {b : Dual ℂ (Vec (Chain L (n+1)))} {w : M →ₗ[ℝ] ℂ}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {F : G ≃ G} {τ η : Form L (n+1)}

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem high_of_row (s : ∀ C, l (base (R.project P) C) = b C) (k : b ≠ 0)
    (a : RowEig (K.ch (n+1)) θ b) (y : ∀ X, K.Negative X → ∀ C, b (dc H (n+1) X C) = 0) :
    K.High R θ l := by
  constructor
  · intro t
    apply k
    apply LinearMap.ext
    intro C
    rw [← s,t]
    rfl
  · intro t z
    obtain ⟨C,rfl⟩ := base_onto (R.project_onto P) z
    rw [ChamberC.modl,← action_project H (K.in_alg t),s,s]
    exact a _ _
  intro X m z
  obtain ⟨C,rfl⟩ := base_onto (R.project_onto P) z
  rw [← action_project H (mem_algebra (closed_full H) m.1),s,y _ m]

theorem extC_ne {A : Type*} [AddCommMonoid A] [Module ℝ A] {u : A →ₗ[ℝ] ℂ}
    (e : u ≠ 0) : extC u ≠ 0 := fun h => e ((row_extC u).symm.trans (by rw [h]; rfl))

theorem no_symbol (a : Absolute H) (h : K.Highest μ ρ) (p : Paired f vol F q τ η)
    (N : Normalised H.horizontal vol F) (t : R.Displays w τ η)
    (stable : R.Stable S) (m : w ∈ S) (test : Criterion K μ ρ R S) : p.NoSymbol := by
  intro ξ z r d
  by_contra v
  have ht : CharH H p.U (extC ξ) (extC r) := by
    unfold CharH CharC
    rwa [row_extC,row_extC]
  obtain ⟨θ,b,cb,nz,wt,y⟩ := highest_character a h p.cov ht (extC_ne z) (extC_ne v)
  obtain ⟨l,s,u⟩ := Cohomology.row_mem p N t stable m cb
  have j : ∀ C, extC l (base (R.project p.re.proj) C) = b C :=
    LinearMap.congr_fun (base_ext (f := (extC l).comp (base (R.project p.re.proj))) (g := b)
      (fun C => by rw [LinearMap.comp_apply,base_inc,extC_inc,u]; rfl))
  have b₀ := high_of_row j nz wt y
  obtain ⟨χ⟩ := Character.evaluation cb
  obtain ⟨g⟩ := frameC K μ
  rcases test (by rwa [row_extC]) b₀ with ⟨l,r⟩|r
  · obtain ⟨B,h₁,h₂,h₃,h₄⟩ := r.witness p.re.proj b₀ h
    obtain ⟨x,e,r⟩ := h.unit
    apply h₄
    rw [j]
    exact restrictionC χ p.normal g (act_brackets H) l e r h₁ h₂ h₃
  obtain ⟨C,h₁,h₂,h₃⟩ := r.witness p.re.proj b₀ h
  apply h₃
  rw [j]
  exact cupC χ p.normal g (act_brackets H) h₁ h₂

end SymbolComplex

end QINilpotent.PaperII
