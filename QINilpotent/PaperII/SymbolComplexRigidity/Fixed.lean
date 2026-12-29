module

public import QINilpotent.PaperII.SymbolComplexRigidity.Test
public import QINilpotent.PaperII.SymbolComplexRigidity.Frame
public import QINilpotent.PaperII.SymbolTestRigidity.Rank

/-! Each essential horizontal block of a normalised map fixes the entire complex test space. -/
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
variable {T : Submodule ℝ (V →L[ℝ] V)} {Y₀ : T} {μ₀ : T →ₗ[ℝ] ℝ}
    {f : SymbolTest.Frame H Y₀ μ₀} {b : Dual ℂ (Vec (Chain L (n+1)))} {w : M →ₗ[ℝ] ℂ}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {F : G ≃ G} {τ η : Form L (n+1)}
open Detection Stratified

theorem fixes (a : Absolute H) (h : K.Highest μ ρ) (pol : PolarGroup (fullGroup H.horizontal))
    (N : Normalised H.horizontal vol F) (stable : R.Stable S) (test : Criterion K μ ρ R S)
    {A : V ≃ₗ[ℝ] V} (r : A ∈ fullGroup H.horizontal)
    (b : essentialBlock H.horizontal vol F A.toLinearMap) (m : w ∈ S) (z : M) :
    w (R.ρ.act (operator A) z) = w z := by
  obtain ⟨τ,v,η,l,t⟩ := R.display w
  obtain ⟨f⟩ := real_frame H
  obtain ⟨_,hf,_⟩ := N.bilip
  obtain ⟨P⟩ := projection pol (kernel_stable H n)
  obtain ⟨d,k⟩ := data_with P f vol hf.locallyLipschitz v
  obtain ⟨d',k'⟩ := data_with P f vol hf.locallyLipschitz l
  let p : Paired f vol F q τ η := ⟨d,d',k.trans k'.symm⟩
  obtain ⟨C,rfl⟩ := R.onto z
  obtain ⟨x,y⟩ := p.fixes N (no_symbol a h p N t stable m test) C.property b
  rw [← R.transform (extend_realises H r),t,t,x,y]

/-- Nontriviality of the action of the complexified derived algebra. -/
def MovesC (R : Cohomology H n q M) (S : Submodule ℂ (M →ₗ[ℝ] ℂ)) :=
  ∃ X ∈ semisimpleC (fullGroup H.horizontal), ∃ l, row l ∈ S ∧ ∃ z, l (dm R X z) ≠ 0

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem moves_iff : MovesC R S ↔ Moves R.ρ S := by
  constructor
  · rintro ⟨X,m,l,t,z,u⟩
    by_contra v
    apply u
    refine sub_induction (motive := fun Y => l (dm R Y z) = 0) m ?_ ?_ ?_
    · intro A n
      suffices l.comp (dm R (inc A)) = 0 from LinearMap.congr_fun this z
      apply base_ext
      intro y
      rw [LinearMap.comp_apply,dm,Diff.dc_inc,base_inc]
      exact of_not_not fun d => v ⟨A,n,row l,t,y,d⟩
    · intro A B d j
      rw [map_add,LinearMap.add_apply,map_add,d,j,add_zero]
    intro r A d
    rw [map_smul,LinearMap.smul_apply,map_smul,d,smul_zero]
  rintro ⟨X,m,l,t,z,u⟩
  refine ⟨inc X,mem_inc.mpr m,extC l,by rwa [row_extC],inc z,?_⟩
  rw [dm,Diff.dc_inc,base_inc,extC_inc]
  exact u

end SymbolComplex

end QINilpotent.PaperII
