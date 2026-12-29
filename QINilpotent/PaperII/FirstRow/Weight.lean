module

public import QINilpotent.PaperII.FirstRow.Maximal

/-! Read the outside loss of a root operator and isolate the
weight of a single evaluation. No basis of a root space is chosen. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W} {u : d.indices}

theorem in_algebra (d : System G T W) (j : W) : d.band j ≤ alg G :=
  iSup_le fun _ => root_le _ _ _

theorem label (m : Y ∈ d.band j) (a : Y ∈ rootSpace G T α) (n : Y ≠ 0) :
    d.label (-α) = j := by
  by_contra v
  apply n
  apply frob_zero
  refine Submodule.iSup_induction _ (motive := fun Z => frob Y Z = 0) m ?_
    (map_zero _) ?_
  · intro β Z h
    exact d.torus.root_orthogonal (fun b => v (by rw [b,β.property])) a h
  intro X Z p q
  rw [map_add,p,q,zero_add]

theorem isolate (m : Y ∈ d.band j) (h : x ∈ hSpace T μ) (α : T →ₗ[ℝ] ℝ) :
    ∃ Z ∈ rootSpace G T α, Z x = (hSpace T (μ+α)).starProjection (Y x) := by
  let L := (hSpace T (μ+α)).starProjection
  refine Submodule.iSup_induction _ (motive := fun B =>
    ∃ Z ∈ rootSpace G T α, Z x = L (B x)) m ?_ ?_ ?_
  · intro β Z a
    by_cases w : α = β.val
    · subst α
      exact ⟨_,a,(Submodule.starProjection_eq_self_iff.mpr (root_shift a h)).symm⟩
    have q : Z x ∈ (hSpace T (μ+α))ᗮ := fun _ p =>
      d.torus.orthogonal (fun z => w (add_left_cancel z)) p (root_shift a h)
    exact ⟨0,Submodule.zero_mem _,((Submodule.starProjection_apply_eq_zero_iff _).mpr q).symm⟩
  · exact ⟨0,Submodule.zero_mem _,(map_zero L).symm⟩
  intro A B p q
  obtain ⟨C,c,r⟩ := p
  obtain ⟨Z,z,s⟩ := q
  refine ⟨C+Z,Submodule.add_mem _ c z,?_⟩
  change C x + Z x = L (A x + B x)
  rw [r,s,map_add]

theorem evaluate (m : Y ∈ inside d j x) (h : x ∈ hSpace T μ) (r : y ∈ d.row 0)
    (w : Y y ∈ hSpace T (μ+α)) : ∃ Z ∈ rootSpace G T α, Z x = Y y := by
  obtain ⟨B,b,f⟩ := m y r
  obtain ⟨Z,z,e⟩ := isolate b h α
  rw [f,Submodule.starProjection_eq_self_iff.mpr w] at e
  exact ⟨Z,z,e⟩

end QINilpotent.PaperII.FirstRow
