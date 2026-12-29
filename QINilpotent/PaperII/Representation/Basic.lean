module

public import QINilpotent.PaperII.Orbit.Conclusion

/-! Representations obtained by orthogonal subquotients. They extend
smoothly to all operators and preserve transposes there. Multiplicativity
is only imposed on the horizontal group. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

structure Rep (G : Subgroup (V ≃ₗ[ℝ] V)) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] where
  act : (V →L[ℝ] V) → W →L[ℝ] W
  smooth : ContDiff ℝ ∞ act
  one : act 1 = 1
  mul : ∀ ⦃A B⦄, A ∈ operators G → B ∈ operators G → act (A*B) = act A * act B
  adj : ∀ A, act (A†) = (act A)†

def ofAction (G : Subgroup (V ≃ₗ[ℝ] V)) (σ : Action V W) : Rep G W where
  act := σ.act
  smooth := σ.smooth
  one := map_one _
  mul := fun _ _ _ _ => map_mul _ _ _
  adj := σ.adj

namespace Rep

variable (ρ : Rep G W)

theorem cont : Continuous ρ.act := ρ.smooth.continuous

theorem vector_cont (w : W) : Continuous (fun A => ρ.act A w) :=
  ρ.cont.clm_apply continuous_const

theorem product (a : A ∈ operators G) (b : B ∈ operators G) (v : W) :
    ρ.act (A*B) v = ρ.act A (ρ.act B v) := by rw [ρ.mul a b]; rfl

theorem injective (a : A ∈ operators G) : Function.Injective (ρ.act A) := by
  obtain ⟨a,ha,rfl⟩ := a
  apply Function.LeftInverse.injective (g := ρ.act (operator a⁻¹))
  intro x
  rw [← ρ.product (mem_operators.mpr (G.inv_mem ha)) (mem_operators.mpr ha),inv_op,ρ.one]
  rfl

theorem nonzero (a : A ∈ operators G) {v : W} (h : v ≠ 0) : ρ.act A v ≠ 0 :=
  fun e => h (ρ.injective a (e.trans (map_zero _).symm))

theorem orthogonal (a : A ∈ operators (K G)) : (ρ.act A)† * ρ.act A = 1 := by
  rw [← ρ.adj,← ρ.mul (mem_K.mp (adj_K a)).1 (mem_K.mp a).1,(mem_K.mp a).2,ρ.one]

theorem norm (a : A ∈ operators (K G)) (v : W) : ‖ρ.act A v‖ = ‖v‖ :=
  orthogonal_norm (ρ.orthogonal a) v

noncomputable def d : (V →L[ℝ] V) →L[ℝ] (W →L[ℝ] W) := fderiv ℝ ρ.act 1

theorem differential : HasFDerivAt ρ.act ρ.d 1 :=
  (ρ.smooth.differentiable (by simp) _).hasFDerivAt

theorem at_zero (X : V →L[ℝ] V) : HasDerivAt (fun s => ρ.act (flow X s)) (ρ.d X) 0 :=
  (show HasFDerivAt ρ.act ρ.d (flow X 0) by rw [flow_unit]; exact ρ.differential).comp_hasDerivAt
    0 (flow_deriv_zero X)

end Rep

end QINilpotent.PaperII.Representation
