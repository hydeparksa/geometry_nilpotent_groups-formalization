module

public import QINilpotent.PaperII.RowLeaves.Criterion

/-! An invariant cyclic summand and its orthogonal complement cut
the highest space into two non-zero pieces whenever the summand
is non-zero and proper. -/
@[expose] public section
namespace QINilpotent.PaperII.Reduction
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Separation
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

noncomputable def side (E : Submodule ℝ V) (b : Bool) : Submodule ℝ V := if b then Eᗮ else E

noncomputable def cut (E F : Submodule ℝ V) (b : Bool) := (side E b).comap F.subtype

omit [FiniteDimensional ℝ V] in
theorem disjoint (E F : Submodule ℝ V) :
    Pairwise fun j k => Disjoint (cut E F j) (cut E F k) := by
  have p : Disjoint (cut E F false) (cut E F true) := by
    refine Submodule.disjoint_def.mpr fun {x} m n => Subtype.ext (inner_self_eq_zero.mp (show ⟪x.val,x.val⟫ = 0 from ?_))
    exact (show x.val ∈ Eᗮ from n) _ m
  intro j k n
  cases j <;> cases k <;> first | exact p | exact p.symm | exact (n rfl).elim

theorem preserves (c : Chamber G D) (E : Submodule ℝ V) (b : Bool) (m : X ∈ alg G) :
    X ∈ preserving (side (Orbit.cyclic G E) b) := by
  cases b
  · exact algebra_preserves c.closed _ m
  intro x hx y hy
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (show x ∈ (Orbit.cyclic G E)ᗮ from hx) _ (algebra_preserves c.closed _
    (adj_alg c.closed c.polar m) _ hy)

theorem spans (c : Chamber G D) (E : Submodule ℝ V) (μ : T →ₗ[ℝ] ℝ) :
    (⨆ b, cut (Orbit.cyclic G E) (hSpace T μ) b) = ⊤ := by
  apply top_unique
  intro x _
  let y : hSpace T μ := ⟨_,projection_weight c.torus c.closed E x.property⟩
  have a : y ∈ cut (Orbit.cyclic G E) (hSpace T μ) false :=
    (Orbit.cyclic G E).starProjection_apply_mem x.val
  have s : x - y ∈ cut (Orbit.cyclic G E) (hSpace T μ) true :=
    Submodule.sub_starProjection_mem_orthogonal _
  have b := Submodule.add_mem _ (Submodule.mem_iSup_of_mem true s)
    (Submodule.mem_iSup_of_mem false a)
  rwa [sub_add_cancel] at b

theorem hits (p : Generated G D μ) (k : x ≠ 0) (m : x ∈ E)
    (w : Orbit.cyclic G E ≠ ⊤) (b : Bool) :
    ∃ y ∈ hSpace T μ, y ∈ side (Orbit.cyclic G E) b ∧ y ≠ 0 := by
  cases b
  · have j : x ∈ Orbit.cyclic G (hSpace T μ) := by rw [p.spans]; exact Submodule.mem_top
    obtain ⟨y,h,n⟩ := projected_nonzero p.polar k j (le_cyclic G E m)
    exact ⟨_,projection_weight p.torus p.closed E h,Submodule.starProjection_apply_mem _ _,n⟩
  by_contra! h
  have a : hSpace T μ ≤ Orbit.cyclic G E := by
    intro y q
    apply Submodule.starProjection_eq_self_iff.mp
    exact (sub_eq_zero.mp (h _
      (Submodule.sub_mem _ q (projection_weight p.torus p.closed E q))
      (Submodule.sub_starProjection_mem_orthogonal _))).symm
  apply w
  exact top_unique (p.spans ▸ (cyclic_le fun A z _ u => cyclic_preserved z E _ (a u)))

end QINilpotent.PaperII.Reduction
