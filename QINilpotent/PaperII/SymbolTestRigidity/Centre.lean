module

public import QINilpotent.PaperII.SymbolTestComplex.Test
public import QINilpotent.PaperII.Detection.Centraliser
public import QINilpotent.PaperII.LinearLaw.Rigidity

/-! Only the part of the perfect derived algebra acting faithfully on the chosen real subspace is needed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open Detection
open scoped RealInnerProductSpace InnerProduct ContDiff
variable {V M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {A X : V →L[ℝ] V}
    {ρ : Rep G M} {E : Submodule ℝ M} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {T : Submodule ℝ (V →L[ℝ] V)}

def Moves (ρ : Rep G M) (S : Submodule ℂ (M →ₗ[ℝ] ℂ)) :=
  ∃ X ∈ derived (alg G), ∃ w ∈ S, ∃ z, w (ρ.d X z) ≠ 0

def kernel (S : Submodule ℂ (M →ₗ[ℝ] ℂ)) : Submodule ℝ M where
  carrier := {x | ∀ w ∈ S, w x = 0}
  zero_mem' := fun w _ => map_zero w
  add_mem' {x y} h k := fun w m => by rw [map_add,h w m,k w m,zero_add]
  smul_mem' r x h := fun w m => by rw [map_smul,h w m,smul_zero]

noncomputable def active (ρ : Rep G M) (E : Submodule ℝ M) :=
  perp (derived (alg G)) (annihilator ρ E)

theorem active_perfect (hg : ClosedGroup G) (p : PolarGroup G) (s : Invariant ρ E) :
    derived (active ρ E) = active ρ E :=
  perfect_perp (closed_alg hg).ideal.closed (stable_alg hg p).derived_stable
    (perfect (closed_alg hg) (stable_alg hg p)) (annihilator_ideal hg s)
    (annihilator_stable hg p s)

theorem active_conj (hg : ClosedGroup G) (s : Invariant ρ E) :
    ConjugationStable G (active ρ E) :=
  (derived_stable hg).perp_stable (annihilator_conj hg s)

theorem active_ne (hg : ClosedGroup G) (p : PolarGroup G) (s : Invariant ρ (kernel S))
    (h : Moves ρ S) : active ρ (kernel S)ᗮ ≠ ⊥ := by
  intro b
  obtain ⟨X,x,w,m,z,t⟩ := h
  have e := (annihilator_stable hg p (s.orthogonal p)).sum (annihilator_le ρ (kernel S)ᗮ)
  rw [← e,show perp _ _ = ⊥ from b,sup_bot_eq] at x
  obtain ⟨u,i,v,j,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := kernel S) z
  apply t
  rw [map_add,x.2 _ j,add_zero]
  exact (invariant_derivative s hg ((closed_alg hg).ideal.le x.1) u i : ρ.d X u ∈ kernel S) _ m

theorem centralises (hg : ClosedGroup G) (p : PolarGroup G) (s : Invariant ρ E)
    (m : a ∈ G) (t : ∀ z ∈ E, ρ.act (operator a) z = z) :
    operator a ∈ centraliser (active ρ E) := by
  have op := mem_operators.mpr m
  have inv := mem_operators.mpr (G.inv_mem m)
  have f (z) (u : z ∈ E) : ρ.act (operator a⁻¹) z = z := by
    have d := t _ (s inv _ u)
    change (ρ.act (operator a) * ρ.act (operator a⁻¹)) z = _ at d
    rw [← ρ.mul op inv,op_inv,ρ.one] at d
    exact d.symm
  intro X x
  have w := (closed_alg hg).ideal.le x.1
  have d := active_conj hg s op inv (op_inv a) (inv_op a) x
  have e : operator a * X * operator a⁻¹ - X ∈ annihilator ρ E := by
    refine ⟨Submodule.sub_mem _ d.1 x.1,fun v q => ?_⟩
    rw [map_sub,ρ.d_conj hg op inv (op_inv a) w]
    change ρ.act (operator a) (ρ.d X (ρ.act (operator a⁻¹) v)) - ρ.d X v = 0
    rw [f _ q,t _ (invariant_derivative s hg w v q),sub_self]
  have z := Submodule.disjoint_def.mp ((annihilator_stable hg p s).disjoint (derived (alg G)))
    _ e ((active ρ E).sub_mem d x)
  have r := congrArg (· * operator a) (sub_eq_zero.mp z)
  rwa [mul_assoc,inv_op,mul_one] at r

end SymbolTest

end QINilpotent.PaperII
