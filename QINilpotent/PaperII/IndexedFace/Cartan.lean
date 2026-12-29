module

public import QINilpotent.PaperII.IndexedFace.Listing

/-! The enlarged Cartan matrix in the convention of split:root. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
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

noncomputable def links (j k : ι) := ⌊-d.root k (coroot (d.root j))⌋₊

theorem links_eq (n : j ≠ l) : (d.links j l : ℝ) = -d.root l (coroot (d.root j)) := by
  have v := nonpos d.toChamber (d.node l) (d.node j) (d.inj.ne n.symm)
  rcases v.eq_or_lt with h|h
  · have w : d.root l (coroot (d.root j)) = 0 := by rw [coroot,map_smul,h,smul_zero]
    simp [links,w]
  obtain ⟨k,t,_⟩ := integer d.toChamber (d.node j).1 (d.node l).1 h
  rw [links,t,Nat.floor_natCast]

theorem links_zero (v : d.links j l = 0) : d.links l j = 0 := by
  by_cases e : j = l
  · subst l; exact v
  have t := sharp_symm (d.root j) (d.root l)
  have w := d.links_eq e
  rw [v,Nat.cast_zero] at w
  rw [evaluate (d.ne j) (d.root l),evaluate (d.ne l) (d.root j),
    neg_eq_zero.mp w.symm,zero_mul] at t
  have k := (mul_eq_zero.mp t).resolve_right (factor_pos (d.ne l)).ne'
  exact Nat.cast_eq_zero (R := ℝ) |>.mp (by rw [d.links_eq (Ne.symm e),k,neg_zero])

noncomputable def matrix : Serre.Datum (Option ι) where
  bond a b := match a,b with
    | none,none => 0
    | none,some j => d.label j
    | some j,none => d.label j
    | some j,some k => d.links j k
  zero a b := by
    cases a <;> cases b
    · exact id
    · exact id
    · exact id
    exact d.links_zero

variable [DecidableEq ι]

theorem old_entry (j k : ι) :
    (d.matrix.entry (some j) (some k) : ℝ) = d.root k (coroot (d.root j)) := by
  by_cases n : j = k
  · subst k
    simp [Serre.Datum.entry,coroot_value (d.ne j)]
  simp [Serre.Datum.entry,matrix,n,d.links_eq n]

theorem first_row (j : ι) :
    (d.matrix.entry none (some j) : ℝ) = -μ (coroot (d.root j)) := by
  simp [Serre.Datum.entry,matrix,d.label_eq]

theorem first_column (j : ι) :
    (d.matrix.entry (some j) none : ℝ) = -μ (coroot (d.root j)) := by
  simp [Serre.Datum.entry,matrix,d.label_eq]

end Listing

end QINilpotent.PaperII.Higher
