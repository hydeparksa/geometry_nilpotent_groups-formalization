module

public import QINilpotent.PaperII.SymbolComplexCartan.Aligned

/-! Maximising a second height in the compact centraliser of the split torus. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}

def fixesSplit (T : Submodule ℝ (V →L[ℝ] V)) (A : V →L[ℝ] V) : Prop :=
  ∀ Z ∈ T, rot A Z = Z

def MaxSkew (G₀ : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V))
    (Z W : V →L[ℝ] V) : Prop :=
  ∀ X ∈ alg G₀, X† = -X → (∀ D ∈ T, br X D = 0) →
    ∀ t, frob Z (turn X W t) ≤ frob Z W

theorem fixesSplit_closed (T : Submodule ℝ (V →L[ℝ] V)) : IsClosed {A | fixesSplit T A} := by
  have e : {A | fixesSplit T A} = ⋂ Z ∈ T, {A | rot A Z = Z} := by
    ext A
    simp only [mem_ofPred_eq,fixesSplit,mem_iInter]
  rw [e]
  exact isClosed_iInter fun Z => isClosed_iInter fun _ => isClosed_eq (rot_cont Z) continuous_const

theorem fixesSplit_mstar (c₀ : Chamber G₀ Y) (a : A' ∈ operators (MatrixGroup.K G₀)) (m : fixesSplit T A') :
    A' ∈ operators (Mstar G₀ Y) := by
  have w : Normalises G₀ T A' :=
    ⟨a,fun D v => by rwa [m D v]⟩
  apply w.of_chamber c₀.closed
  rw [show w.onT Y = Y from Subtype.ext (m _ Y.property)]
  exact c₀.regular.mem

theorem skew_factors (c₀ : Chamber G₀ Y) (a : A' ∈ operators G₀) (Z : V →L[ℝ] V) :
    ∃ B ∈ MatrixGroup.principal G₀, ∃ F ∈ operators (Mstar G₀ Y),
      A' = B * F ∧ MaxSkew G₀ T Z (rot F Z) := by
  obtain ⟨P,p,C,c,rfl⟩ := c₀.torus.factors c₀.closed c₀.polar c₀.regular a
  have h := (height_cont Z).comp (continuous_id.mul_const C)
  have f : fixesSplit T 1 := fun D _ => rot_one D
  obtain ⟨F,⟨u,v⟩,m⟩ := (c₀.closed.compact_principal.inter_right
    (fixesSplit_closed T)).exists_isMaxOn ⟨1,principal_one _,f⟩ h.continuousOn
  have t := operators_mul (fixesSplit_mstar c₀ (principal_sub _ u) v) c
  obtain ⟨b,_,rfl⟩ := principal_sub _ u
  refine ⟨_,principal_mul p (principal_mono (K_le G₀) (principal_inv u)),_,t,?_,?_⟩
  · rw [mul_assoc,← mul_assoc (operator b⁻¹),inv_op,one_mul]
  intro X x y z r
  have k := c₀.closed.skew_principal x y r
  have d : fixesSplit T (flow X r * operator b) := by
    intro D n
    have e : Commute X D := sub_eq_zero.mp (z D n)
    have j : Commute (flow X r) D := (e.smul_left r).exp_left
    rw [rot_mul,v D n,rot_eq,j.eq,mul_assoc,K_mul_adj (principal_sub _ k),mul_one]
  rw [← height_turn y,← mul_assoc]
  exact m ⟨principal_mul k u,d⟩

end SymbolComplex

end QINilpotent.PaperII
