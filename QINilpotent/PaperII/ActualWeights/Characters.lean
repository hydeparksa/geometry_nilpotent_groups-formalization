module

public import QINilpotent.PaperII.FaceBound.Dual

/-! The full torus character remembers every ordinary coordinate once the layer is fixed. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] [Fintype ι] {a b₁ : Option ι → ℤ}

omit [DecidableEq ι] in
noncomputable def character (a : Option ι → ℤ) := (a none : ℝ) • μ - d.loss a

omit [DecidableEq ι] in
theorem distinct (e : a none = b₁ none) (n : a ≠ b₁) :
    d.character a ≠ d.character b₁ := by
  intro t
  rw [character,character,e,sub_right_inj] at t
  apply n
  funext k
  cases k with
  | none => exact e
  | some k =>
    have h := LinearMap.congr_fun t (d.dual k)
    rw [d.loss_dual,d.loss_dual] at h
    exact_mod_cast h

theorem label_mark (a : Option ι → ℤ) (j : ι) :
    d.character a (coroot (d.root j)) = -(Serre.mark d.matrix (some j) a : ℝ) := by
  rw [← Serre.Symmetriser.integral_row,d.row_some,character,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,loss,neg_sub]

theorem single (j : ι) : d.character (Serre.unit (some j)) = -d.root j := by
  classical
  simp [character,loss,combination,Serre.unit,Pi.single_apply,ite_smul]

omit [DecidableEq ι] in
theorem add (a b : Option ι → ℤ) :
    d.character (a+b) = d.character a + d.character b := by
  simp only [character,loss,combination,Pi.add_apply,Int.cast_add,add_smul,Finset.sum_add_distrib]
  abel

theorem move_down (a : Option ι → ℤ) (j : ι) :
    d.character (a + Serre.unit (some j)) = d.character a + -d.root j := by
  rw [d.add,d.single]

theorem move_up (a : Option ι → ℤ) (j : ι) :
    d.character (a - Serre.unit (some j)) = d.character a + d.root j := by
  have t := d.move_down (a - Serre.unit (some j)) j
  rw [sub_add_cancel,← sub_eq_add_neg] at t
  exact sub_eq_iff_eq_add.mp t.symm

end Listing

end QINilpotent.PaperII.Higher
