module

public import QINilpotent.PaperII.SymbolComplexRoot.Line

/-! Whenever two positive roots add to a root the corresponding lowering bracket fills its root space. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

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
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)

include p h

theorem At.orth_split (a : K.At (-(β+γ)) X') (b : K.At (-β) Y') (c : K.At (-γ) Z')
    (v : 0 < γ K.dir) (k : Z' ≠ 0) (t : comm V Y' Z' = 0) :
    comm V (starOp Y') X' = 0 := by
  have r := (b.star p h).bracket a
  rw [show - -β + -(β+γ) = -γ by abel] at r
  apply c.orth_zero p h r k v
  rw [← comm_adj,t,RealPair.h_zero]
  rfl

theorem At.bracket_ne (a : K.At (-(β+γ)) X') (b : K.At (-β) Y') (c : K.At (-γ) Z')
    (u : 0 < β K.dir) (v : 0 < γ K.dir) (n : X' ≠ 0) (m : Y' ≠ 0) (k : Z' ≠ 0) :
    comm V Y' Z' ≠ 0 := by
  intro t
  have r := root_inner_nonpos m n (a.orth_split p h b c v k t)
  have a' : K.At (-(γ+β)) X' := by rwa [add_comm]
  have s := root_inner_nonpos k n (a'.orth_split p h c b u m (by rw [comm_skew,t,neg_zero]))
  have q := (hilbert V).h_pos (a.root_ne n (add_pos u v))
  nth_rw 2 [a.root_add p h b c n m k rfl] at q
  rw [map_add,Complex.add_re] at q
  exact q.not_ge (add_nonpos r s)

theorem At.split (a : K.At (-δ) X') (l : 0 < δ K.dir) (n : X' ≠ 0)
    (b : β ∈ K.positiveRoots) (c : γ ∈ K.positiveRoots) (e : δ = β+γ) :
    ∃ Y Z, K.At (-β) Y ∧ K.At (-γ) Z ∧ X' = comm V Y Z := by
  subst δ
  obtain ⟨u,Y,m,f⟩ := b
  obtain ⟨v,Z,k,g⟩ := c
  have r := f.bracket g
  rw [← neg_add] at r
  obtain ⟨t,z⟩ := r.line p h a (a.bracket_ne p h f g u v n m k) l
  refine ⟨t • Y,Z,⟨Submodule.smul_mem _ t f.1,fun i => ?_⟩,g,?_⟩
  · rw [map_smul,f.2 i,smul_comm]
  rw [z,map_smul,LinearMap.smul_apply]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
