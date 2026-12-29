module

public import QINilpotent.PaperII.Representation.Exponential

/-! Equivariance of the infinitesimal action under conjugation and
the bracket identity obtained by differentiating it. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    (ρ : Rep G W)

theorem Rep.d_conj (hg : ClosedGroup G) (a : A ∈ operators G) (b : B ∈ operators G)
    (e : A * B = 1) (x : X ∈ alg G) : ρ.d (A*X*B) = ρ.act A * ρ.d X * ρ.act B := by
  let f (t : ℝ) := A * flow X t * B
  have d : HasDerivAt f (A*X*B) 0 := ((flow_deriv_zero X).const_mul A).mul_const B
  have c : HasFDerivAt ρ.act ρ.d (f 0) := by
    unfold f
    rw [flow_unit,mul_one,e]
    exact ρ.differential
  apply (c.comp_hasDerivAt 0 d).unique
  apply (((ρ.at_zero X).const_mul (ρ.act A)).mul_const (ρ.act B)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_def,f,ρ.mul (operators_mul a (hg.line x t)) b,ρ.mul a (hg.line x t)]

theorem Rep.d_rot (hg : ClosedGroup G) (a : A ∈ operators (K G)) (x : X ∈ alg G) :
    ρ.d (rot A X) = rot (ρ.act A) (ρ.d X) := by
  rw [rot_eq,rot_eq,ρ.d_conj hg (mem_K.mp a).1 (mem_K.mp (adj_K a)).1 (K_mul_adj a) x,ρ.adj]

theorem Rep.d_rotate (hg : ClosedGroup G) (a : A ∈ operators (K G)) (x : X ∈ alg G) (v : W) :
    ρ.d (rot A X) (ρ.act A v) = ρ.act A (ρ.d X v) := by
  rw [ρ.d_rot hg a x]
  change (rot (ρ.act A) (ρ.d X) * ρ.act A) v = _
  rw [rot_eq,mul_assoc,ρ.orthogonal a,mul_one]
  rfl

theorem Rep.d_turn (hg : ClosedGroup G) (x : X ∈ alg G) (y : Y ∈ alg G) (s : ℝ) :
    ρ.d (turn X Y s) = turn (ρ.d X) (ρ.d Y) s := by
  rw [turn,ρ.d_conj hg (hg.line x _) (hg.line x _) (flow_pair X s) y,ρ.line hg x,ρ.line hg x,turn]

theorem Rep.d_br (hg : ClosedGroup G) (x : X ∈ alg G) (y : Y ∈ alg G) :
    ρ.d (br X Y) = br (ρ.d X) (ρ.d Y) := by
  have d := turn_deriv X Y 0
  have e := turn_deriv (ρ.d X) (ρ.d Y) 0
  rw [turn_zero] at d e
  apply (ρ.d.hasFDerivAt.comp_hasDerivAt 0 d).unique
  exact e.congr_of_eventuallyEq (.of_forall fun s => ρ.d_turn hg x y s)

theorem Rep.turns (hg : ClosedGroup G) (x : X ∈ alg G) (y : Y ∈ operators G) (s : ℝ) :
    ρ.act (turn X Y s) = turn (ρ.d X) (ρ.act Y) s := by
  rw [turn,ρ.mul (operators_mul (hg.line x _) y) (hg.line x _),ρ.mul (hg.line x _) y,
    ρ.line hg x,ρ.line hg x,turn]

end QINilpotent.PaperII.Representation
