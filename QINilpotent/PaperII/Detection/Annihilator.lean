module

public import QINilpotent.PaperII.Detection.Eigenlines

/-! The kernel on the cyclic span is a transpose-stable ideal,
invariant under conjugation by the full group. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {u z : W}
    {ℓ : Dual ℝ W} {L : Submodule ℝ W} {S : W →L[ℝ] W}

def annihilator (ρ : Rep G W) (L : Submodule ℝ W) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | X ∈ derived (alg G) ∧ ∀ w ∈ L, ρ.d X w = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun w _ => by rw [map_zero]; rfl⟩
  add_mem' := fun {X Y} x y => ⟨Submodule.add_mem _ x.1 y.1,fun w m => by
    rw [map_add]
    change ρ.d X w + ρ.d Y w = _
    rw [x.2 _ m,y.2 _ m,zero_add]⟩
  smul_mem' := fun t X x => ⟨Submodule.smul_mem _ t x.1,fun w m => by
    rw [map_smul]
    change t • ρ.d X w = _
    rw [x.2 _ m,smul_zero]⟩

theorem annihilator_le (ρ : Rep G W) (L : Submodule ℝ W) :
    annihilator ρ L ≤ derived (alg G) := fun _ h => h.1

theorem annihilator_ideal (hg : ClosedGroup G) (l : Invariant ρ L) :
    IdealIn (annihilator ρ L) (derived (alg G)) := by
  refine ⟨annihilator_le ρ L,?_⟩
  intro X Y x y
  have t := (closed_alg hg).ideal
  refine ⟨t.closed x y.1,fun w m => ?_⟩
  rw [ρ.d_br hg (t.le x) (t.le y.1)]
  change ρ.d X (ρ.d Y w) - ρ.d Y (ρ.d X w) = _
  rw [y.2 _ m,y.2 _ (invariant_derivative l hg (t.le x) _ m),map_zero,sub_zero]

theorem annihilator_stable (hg : ClosedGroup G) (p : PolarGroup G) (l : Invariant ρ L) :
    Stable (annihilator ρ L) := by
  intro X x
  have m := (stable_alg hg p).derived_stable x.1
  refine ⟨m,fun w b => ?_⟩
  have d := invariant_derivative l hg ((closed_alg hg).ideal.le m) _ b
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have e : ∀ z ∈ L, ⟪ρ.d (X†) w,z⟫ = 0 := by
    intro z h
    rw [ρ.d_adj,ContinuousLinearMap.adjoint_inner_left,x.2 _ h,inner_zero_right]
  exact e _ d

theorem annihilator_conj (hg : ClosedGroup G) (l : Invariant ρ L) :
    ConjugationStable G (annihilator ρ L) := by
  intro A B a b e r X x
  refine ⟨derived_stable hg a b e r x.1,fun w m => ?_⟩
  rw [ρ.d_conj hg a b e ((closed_alg hg).ideal.le x.1)]
  change ρ.act A (ρ.d X (ρ.act B w)) = 0
  rw [x.2 _ (l b _ m),map_zero]

end QINilpotent.PaperII.Detection
