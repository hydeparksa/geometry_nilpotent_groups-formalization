module

public import QINilpotent.PaperII.DoubleWall.Transport

/-! Paper II §12. Two orthogonal long units determine a third
at a short unit. The order of the triple records the sign of
the product. -/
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

structure Triple (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ)
    (X A B C : V →L[ℝ] V) : Prop where
  u : UnitLowering G α X
  a : UnitLowering G (α+α) A
  b : UnitLowering G (α+α) B
  c : UnitLowering G (α+α) C
  ab : dot (α+α) A B = 0
  ac : dot (α+α) A C = 0
  bc : dot (α+α) B C = 0
  prod : cliff A (cliff B X) = cliff C X

variable (d : Pair G D α)
include d

theorem Pair.unit_cliff (z : UnitLowering G (α+α) Z) (u : UnitLowering G α X) :
    UnitLowering G α (cliff Z X) :=
  ⟨d.short_mem z.1 u.1, (d.isometry z.1 z.1 u).trans z.2⟩

theorem Pair.triple (u : UnitLowering G α X) (a : UnitLowering G (α+α) A)
    (b : UnitLowering G (α+α) B) (o : dot (α+α) A B = 0) :
    ∃ C, Triple G α X A B C := by
  let C := cross (cliff A X) (cliff B X)
  have c : C ∈ rootSpace G T (-(α+α)) := d.long_mem (d.short_mem a.1 u.1) (d.short_mem b.1 u.1)
  have e : cliff A (cliff B X) = cliff C X := d.product u a.1 b.1 o
  refine ⟨C,u,a,b,⟨c,?_⟩,o,?_,?_,e⟩
  · rw [← d.isometry c c u,← e]
    exact (d.unit_cliff a (d.unit_cliff b u)).2
  · rw [← d.isometry c a.1 u,← e,d.dot_image a.1 (d.short_mem b.1 u.1),
      dot_symm α X,perpendicular,mul_zero]
  · rw [← d.isometry c b.1 u,← e,dot_symm,perpendicular]

theorem Triple.bc_prod (t : Triple G α X A B C) : cliff B (cliff C X) = cliff A X := by
  rw [← t.prod,d.anticommute t.b.1 t.a.1 ((dot_symm _ _ _).trans t.ab)
    (d.short_mem t.b.1 t.u.1),d.square t.b.1 t.u.1,t.b.2,neg_one_smul,map_neg,neg_neg]

theorem Triple.ca_prod (t : Triple G α X A B C) : cliff C (cliff A X) = cliff B X := by
  rw [d.anticommute t.c.1 t.a.1 ((dot_symm _ _ _).trans t.ac) t.u.1,← t.prod,
    d.square t.a.1 (d.short_mem t.b.1 t.u.1),t.a.2,neg_one_smul,neg_neg]

end QINilpotent.PaperII.DoubleWall
