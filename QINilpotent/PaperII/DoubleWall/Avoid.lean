module

public import QINilpotent.PaperII.DoubleWall.Multiplicities

/-! Paper II §12. In the exceptional dimensions one can choose
an oriented triple at u perpendicular to any prescribed long
direction. This will detect the scalar centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {C W : V →L[ℝ] V}

variable (d : Pair G D α)
include d

theorem Pair.perp_triple (h : 3 < multiplicity G (α+α))
    (u : UnitLowering G α X) (w : UnitLowering G (α+α) W) :
    ∃ A B C, Triple G α X A B C ∧ Fourth G α A B C W := by
  obtain ⟨A,a,o⟩ := second_unit d.long (by omega) W
  obtain ⟨Z,t⟩ := d.triple u w a o
  obtain ⟨B,f⟩ := d.fourth h W A Z
  obtain ⟨C,l⟩ := d.triple u a f.w ((dot_symm _ _ _).trans f.wb)
  refine ⟨A,B,C,l,w,o,(dot_symm _ _ _).trans f.wa,?_⟩
  rw [← d.isometry l.c.1 w.1 u,← l.prod,← neg_eq_zero,← cliff_skew,
    d.anticommute a.1 w.1 ((dot_symm _ _ _).trans o) u.1,t.prod,map_neg (dot _),
    LinearMap.neg_apply,d.isometry f.w.1 t.c.1 u,dot_symm _ Z B,f.wc,neg_zero]

theorem Pair.perp_product (h : 3 < multiplicity G (α+α))
    (u : UnitLowering G α X) (z : Z ∈ rootSpace G T (-(α+α))) (n : Z ≠ 0) :
    ∃ A B C, Triple G α X A B C ∧ cliff A (cliff B (cliff C (cliff Z X))) = cliff Z X := by
  let k := (Real.sqrt (dot (α+α) Z Z))⁻¹
  have p : k ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (dot_pos (ne_of_positive d.long) n)).ne'
  obtain ⟨A,B,C,t,f⟩ := d.perp_triple h u (Strings.normalise (ne_of_positive d.long) z n)
  have reduce : ∀ R, dot (α+α) (k • Z) R = 0 → dot (α+α) R Z = 0 := by
    intro R e
    rw [map_smul (dot _),LinearMap.smul_apply] at e
    exact (dot_symm _ _ _).trans ((smul_eq_zero.mp e).resolve_left p)
  refine ⟨A,B,C,t,?_⟩
  rw [t.long_volume d z,reduce A f.wa,reduce B f.wb,reduce C f.wc]
  simp

end QINilpotent.PaperII.DoubleWall
