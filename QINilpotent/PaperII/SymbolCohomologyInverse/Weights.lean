module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Horizontal

/-! Highest spaces and losses in the inverse-pullback convention. -/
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
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
namespace Inverse

def HasWeight (K : ChamberC H ι) (n q : ℕ) (θ : ι → ℝ) :=
  ∃ z ≠ 0, Eig (axis K n q) θ z

def NoHigher (K : ChamberC H ι) (μ : ι → ℝ) (n q : ℕ) (δ : ι → ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃θ⦄, δ - (j • μ - θ) ∈ K.cone → ¬ HasWeight K n j θ

noncomputable def highestSpace (K : ChamberC H ι) (S : Submodule ℂ (Classes H 0 n q))
    (θ : ι → ℝ) : Submodule ℂ (Classes H 0 n q) where
  carrier := {z | z ∈ S ∧ Eig (axis K n q) θ z ∧ ∀ X, ∀ h : K.Positive X,
    dAct (mem_algebra (closed_full H) h.1) n q z = 0}
  zero_mem' := ⟨S.zero_mem,fun _ => by rw [map_zero,smul_zero],fun _ _ => map_zero _⟩
  add_mem' := by
    rintro u v ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨S.add_mem a d,fun t => by rw [map_add,b t,e t,smul_add],
      fun X t => by rw [map_add,c X t,f X t,zero_add]⟩
  smul_mem' := by
    rintro w u ⟨a,b,c⟩
    exact ⟨S.smul_mem w a,fun t => by rw [map_smul,b t,smul_comm],
      fun X t => by rw [map_smul,c X t,smul_zero]⟩

theorem weight_iff (p : PolarGroup (fullGroup H.horizontal)) :
    HasWeight K n q θ ↔ Cohom.HasWeight K.opposite n q θ := by
  rw [HasWeight,axis_eq p,Cohom.HasWeight]

theorem noHigher_iff (p : PolarGroup (fullGroup H.horizontal)) :
    NoHigher K μ n q δ ↔ Cohom.NoHigher K.opposite μ n q δ := by
  simp only [NoHigher,weight_iff p,Cohom.NoHigher,K.opposite_cone p]

theorem highestSpace_eq (p : PolarGroup (fullGroup H.horizontal))
    (K : ChamberC H ι) (S : Submodule ℂ (Classes H 0 n q)) (θ : ι → ℝ) :
    highestSpace K S θ = Cohom.highestSpace K.opposite S θ := by
  ext z
  constructor
  · rintro ⟨v,t,b⟩
    rw [axis_eq p] at t
    refine ⟨v,t,fun X m => ?_⟩
    have d := b X (ChamberC.opposite_negative.mp m)
    rwa [dAct,LinearMap.neg_apply,neg_eq_zero] at d
  rintro ⟨v,t,b⟩
  rw [← axis_eq p] at t
  refine ⟨v,t,fun X m => ?_⟩
  rw [dAct,LinearMap.neg_apply,b X (ChamberC.opposite_negative.mpr m),neg_zero]

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
