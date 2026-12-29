module

public import QINilpotent.PaperII.FirstRow.Failure

/-! Record the information about the root vector needed after
the projection argument. Its norm need not be fixed. -/
@[expose] public section
namespace QINilpotent.PaperII.Wall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit FirstRow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {g : Generated G D μ} {o : Outside G D J H}

structure Witness (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (x : V) (γ : T →ₗ[ℝ] ℝ) (Y : V →L[ℝ] V) : Prop where
  positive : γ ∈ Span.positive G D
  root : Y ∈ rootSpace G T (-γ)
  acts : Y ∉ Loss.annihilating (piece μ J)
  kills : ∀ v ∈ piece μ J, (Y†) v = 0
  commutes : ∀ α ∈ J, ∀ X ∈ rootSpace G T (-α), br (X†) Y = 0
  image : ∀ ξ ∈ AddSubmonoid.closure J, ∀ v ∈ hSpace T (μ-ξ),
    ∃ Z ∈ rootSpace G T (-(γ+ξ)), Z x = Y v

theorem Witness.ne (w : Witness G D μ J x γ Y) : Y ≠ 0 :=
  fun e => w.acts (e.symm ▸ (Submodule.zero_mem _))

omit [FiniteDimensional ℝ V] in
theorem below (m : ξ ∈ AddSubmonoid.closure J) : hSpace T (μ-ξ) ≤ piece μ J :=
  in_piece (by rwa [sub_sub_cancel])

theorem raise_zero (c : Chamber G D) (u : Highest G D μ)
    (p : 0 < α D) (a : X ∈ rootSpace G T (-α)) (m : x ∈ hSpace T μ) : (X†) x = 0 :=
  u.kills (c.torus.adj_lowering c.closed c.polar
    (mem_lowering (by rw [LinearMap.neg_apply]; exact neg_lt_zero.mpr p) a)) m

theorem witness (g : Generated G D μ) (j : J ⊆ nodes G D) (o : Outside G D J H)
    (b : β ∈ nodes G D) (n : β ∉ J) (m : x ∈ hSpace T μ)
    (l : Leading (Loss.quotient g o) D ((Loss.quotient g o).label β) x γ Y) :
    Witness G D μ J x γ Y := by
  let d := Loss.quotient g o
  have p : 0 < d.height (d.label β) := by
    rw [d.eval]
    exact (o.unit _ b n).symm ▸ zero_lt_one
  have a : γ ∈ positive G D := by
    have r : γ H = 1 := (d.eval γ).symm.trans
      ((congrArg d.height l.outside).trans ((d.eval β).trans (o.unit _ b n)))
    have q := positive_of_outside g.toChamber o l.root l.ne
      (by rw [LinearMap.neg_apply,r]; exact neg_lt_zero.mpr zero_lt_one)
    rwa [neg_neg] at q
  refine ⟨a,l.root,?_,?_,?_,?_⟩
  · rw [← Loss.quotient_row g o]
    exact l.acts
  · rw [← Loss.quotient_row g o]
    exact fun _ v => l.killed p v
  · intro α h X z
    exact l.commutes z (j h).1.1 ((Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span h)) (raise_zero g.toChamber g.highest (j h).1.1 z m)
  intro ξ f v r
  have q : v ∈ d.row 0 := (Loss.quotient_row g o).symm ▸ (below f r)
  apply FirstRow.evaluate l.mem.2 m q
  rw [show μ + -(γ + ξ) = μ - ξ + -γ by abel]
  exact root_shift l.root r

end QINilpotent.PaperII.Wall
