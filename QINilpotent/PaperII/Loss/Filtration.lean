module

public import QINilpotent.PaperII.Loss.Sum

/-! Filter the rows by height. A sum of homogeneous operators
respects every bound respected by each of its summands. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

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
variable {d : System G T W}

noncomputable def System.region (d : System G T W) (p : ℝ → Prop) : Submodule ℝ V :=
  ⨆ j : {j | p (d.height j)}, d.row j.val

theorem System.row_le (d : System G T W) {p : ℝ → Prop}
    (m : p (d.height j)) : d.row j ≤ d.region p :=
  le_iSup (fun j : {j | p (d.height j)} => d.row j.val) ⟨j,m⟩

theorem System.everywhere (d : System G T W) : d.region (0 ≤ ·) = ⊤ := by
  apply top_unique
  rw [← d.torus.horizontal.2]
  refine iSup_le fun ν x m => ?_
  by_cases n : x = 0
  · rw [n]; exact Submodule.zero_mem _
  have t := d.exposed.bound ν (mem_weights.mpr ⟨_,m,n⟩)
  have e : 0 ≤ d.height (d.label (d.highest-ν)) := by
    rwa [d.eval,LinearMap.sub_apply,sub_nonneg]
  exact d.row_le (p := (0 ≤ ·)) e (d.enter rfl m)

theorem System.exclude (d : System G T W) {p : ℝ → Prop}
    (h : ¬ p (d.height j)) : d.region p ≤ (d.row j)ᗮ := by
  refine iSup_le fun a => d.orthogonal ?_
  exact fun e => h (e ▸ a.property)

theorem System.band_move (d : System G T W) {p q : ℝ → Prop}
    (m : X ∈ d.band j) (h : ∀ t, p t → q (t + d.height j))
    (a : x ∈ d.region p) : X x ∈ d.region q := by
  refine Submodule.iSup_induction _ (motive := fun v => X v ∈ d.region q) a ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro l v b
    exact d.row_le (by rw [map_add]; exact h _ l.property) (d.shift m b)
  intro v w l k
  rw [map_add]
  exact Submodule.add_mem _ l k

theorem System.portion_move (d : System G T W) {p q : ℝ → Prop}
    (v : d.Parameters) {s : Finset d.indices}
    (h : ∀ a ∈ s, ∀ t, p t → q (t + d.height a.val))
    (m : x ∈ d.region p) : d.portion s v x ∈ d.region q := by
  rw [d.portion_apply]
  have e := map_sum (ContinuousLinearMap.apply ℝ V x) (fun a : d.indices => (v a).val) s
  change (∑ a ∈ s, (v a).val) x = ∑ a ∈ s, (v a).val x at e
  rw [e]
  exact Submodule.sum_mem _ (fun a b => d.band_move (d.part_le _ (v a).property) (h _ b) m)

end QINilpotent.PaperII.Loss
