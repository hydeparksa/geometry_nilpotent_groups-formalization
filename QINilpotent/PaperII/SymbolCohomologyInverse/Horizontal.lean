module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Algebra

/-! Horizontal covectors with their contragredient action and highest weights. -/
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

noncomputable def horizontal (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) :=
  -(dv H X).dualMap

theorem horizontal_apply (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (ρ : Dual ℂ (Vec V))
    (u : Vec V) : horizontal H X ρ u = -ρ (dv H X u) := rfl

theorem horizontal_flat (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (u : Vec V) :
    horizontal H (negTranspose V X) ((euclid V).flat u) = (euclid V).flat (dv H X u) := by
  apply LinearMap.ext
  intro v
  rw [horizontal_apply,dv_bil,negTranspose_apply,map_neg,LinearMap.neg_apply,map_neg,neg_neg]

def Irreducible (H : Stratified e D i c) :=
  ∀ S : Submodule ℂ (Dual ℂ (Vec V)),
    (∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ l ∈ S, horizontal H X l ∈ S) →
      S = ⊥ ∨ S = ⊤

theorem irreducible_iff : Irreducible H ↔ AbsoluteDual H := by
  simp only [Irreducible,AbsoluteDual,horizontal,LinearMap.neg_apply,Submodule.neg_mem_iff]
  rfl

theorem irreducible_of_absolute (p : PolarGroup (fullGroup H.horizontal))
    (a : Absolute H) : Irreducible H := by
  intro S h
  have t := a (S.comap (euclid V).flat.toLinearMap) (fun X m u r => by
    change (euclid V).flat (dv H X u) ∈ S
    rw [← horizontal_flat]
    exact h _ (negTranspose_mem (closed_full H) p m) _ r)
  rcases t with t|t
  · left
    apply eq_bot_iff.mpr
    intro l b
    obtain ⟨u,rfl⟩ := (euclid V).flat.surjective l
    have d : u ∈ S.comap (euclid V).flat.toLinearMap := b
    rw [t,Submodule.mem_bot] at d
    rw [d,map_zero]
    exact Submodule.zero_mem _
  right
  apply top_unique
  intro l _
  obtain ⟨u,rfl⟩ := (euclid V).flat.surjective l
  exact show u ∈ S.comap (euclid V).flat.toLinearMap by rw [t]; exact Submodule.mem_top

structure Highest (K : ChamberC H ι) (μ : ι → ℝ) (ρ : Dual ℂ (Vec V)) : Prop where
  ne : ρ ≠ 0
  wt : Eig (fun t => horizontal H (K.axis t)) μ ρ
  top : ∀ X, K.Positive X → horizontal H X ρ = 0

theorem highest_iff : Highest K μ ρ ↔ K.opposite.Highest μ ρ := by
  constructor
  · rintro ⟨v,t,b⟩
    refine ⟨v,fun j u => ?_,fun X m y => ?_⟩
    · rw [ChamberC.hor,ChamberC.opposite_axis,map_neg,LinearMap.neg_apply,map_neg]
      exact LinearMap.congr_fun (t j) u
    have q := LinearMap.congr_fun (b X (ChamberC.opposite_negative.mp m)) y
    rwa [horizontal_apply,LinearMap.zero_apply,neg_eq_zero] at q
  rintro ⟨v,t,b⟩
  refine ⟨v,fun j => LinearMap.ext fun u => ?_,fun X m => LinearMap.ext fun y => ?_⟩
  · have q := t j u
    rw [ChamberC.hor,ChamberC.opposite_axis,map_neg,LinearMap.neg_apply,map_neg] at q
    exact q
  rw [horizontal_apply,b _ (ChamberC.opposite_negative.mpr m),neg_zero]
  rfl

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
