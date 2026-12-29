module

public import QINilpotent.PaperII.Rotations.Neutral

/-! Pass from the Clifford line calculation to the hypotheses
of the operator calculation in long dimensions three and seven. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

include d in
theorem Pair.has_unit (A : rootSpace G T (-(α+α))) (n : A ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ UnitLowering G (α+α) (r • A.val) := by
  have p := ne_of_positive d.long
  have a : A.val ≠ 0 := fun h => n (Subtype.ext h)
  exact ⟨_,inv_ne_zero (Real.sqrt_pos.mpr (dot_pos p a)).ne',
    Strings.normalise p A.property a⟩

theorem Pair.products (r : multiplicity G (α+α) = 3) :
    d.system.products ≤ LinearMap.range d.system.J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,B,o,rfl⟩
  by_cases a : A = 0
  · rw [a,map_zero,zero_mul]
    exact Submodule.zero_mem _
  by_cases b : B = 0
  · rw [b,map_zero,mul_zero]
    exact Submodule.zero_mem _
  obtain ⟨i,ni,u⟩ := d.has_unit A a
  obtain ⟨j,nj,v⟩ := d.has_unit B b
  obtain ⟨X,x⟩ := unit_exists d.short
  rw [d.long_dot] at o
  have k : dot (α+α) (i • A.val) (j • B.val) = 0 := by
    rw [map_smul (dot _),LinearMap.smul_apply,map_smul,o,smul_zero,smul_zero]
  obtain ⟨C,t⟩ := d.triple x u v k
  apply (Submodule.smul_mem_iff _ (mul_ne_zero ni nj)).mp
  rw [mul_smul,← mul_smul_comm,← smul_mul_assoc,← map_smul,← map_smul]
  refine ⟨⟨C,t.c.1⟩,?_⟩
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rw [mul_apply_eq_comp,d.J_apply,d.J_apply,d.J_apply,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower]
  exact (t.hamilton d r Y.property).symm

theorem Pair.trivial_kernel (r : multiplicity G (α+α) = 7) : d.system.central = ⊥ := by
  apply eq_bot_iff.mpr
  intro R h
  obtain ⟨k,c⟩ := d.system.central_iff.mp h
  change R = 0
  apply d.skew_centraliser R (fun {Z} z => c ⟨Z,z⟩) (by omega)
  intro X
  rw [dot_symm]
  exact d.system.short.perp k X

end QINilpotent.PaperII.DoubleWall
