module

public import QINilpotent.PaperII.NeutralGroup.Orientation

/-! Paper II §12, mult:rotation, group assertions. The
identity component used throughout belongs to the chamber
group. In the complex case unitarity can be tested at any
one non-zero generator. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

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
    {R : Module.End ℝ (rootSpace G T (-α))}
    {L : Module.End ℝ (rootSpace G T (-(α+α)))}

theorem connected_chamber (c : ClosedGroup G) (D : T) (a : A ∈ connected G T) :
    A ∈ operators (Mstar G D) := by
  obtain ⟨k,t⟩ := connected_mem a
  refine mem_Mstar.mpr ⟨t.normal k,?_⟩
  intro X x
  induction x using raising_induction with
  | mem β h Y y =>
    have e := (t.normal k).root c y
    rw [t.trivial k] at e
    exact mem_raising h e
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v

theorem Pair.complex_linear (r : multiplicity G (α+α) = 1) (h : d.system.short.Orthogonal R)
    {z : rootSpace G T (-(α+α))} (n : z ≠ 0) (k : Commute R (d.system.J z)) :
    ∃ B, ∃ b : B ∈ connected G T, still G α B ∧ action d.closed b α = R := by
  apply d.unitary (.inl r) h
  intro w
  obtain ⟨t,rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) r n w
  rw [map_smul]
  exact k.smul_right t

theorem mult_rotation (a : A ∈ operators (Mstar G D))
    (e : (mem_Mstar.mp a).1.twist α = α) :
    let l : (mem_Mstar.mp a).1.twist (α+α) = α+α := congrArg₂ (· + ·) e e
    let R := rootAction d.closed (mem_Mstar.mp a).1 e
    let L := rootAction d.closed (mem_Mstar.mp a).1 l
    ((∃ B, ∃ b : B ∈ connected G T, action d.closed b α = R) ↔
      (multiplicity G (α+α) = 1 → L = 1)) ∧
    (multiplicity G (α+α) = 1 → LinearMap.det R = LinearMap.det L ^ (multiplicity G α / 2)) ∧
    (1 < multiplicity G (α+α) → LinearMap.det R = 1) := by
  have t := d.root_symmetry (mem_Mstar.mp a).1 e (congrArg₂ (· + ·) e e)
  exact ⟨d.short_lift t,d.orientation t⟩

end QINilpotent.PaperII.DoubleWall
