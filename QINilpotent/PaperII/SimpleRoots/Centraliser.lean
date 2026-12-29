module

public import QINilpotent.PaperII.SimpleRoots.Alternative

/-! Every skew neutral operator commutes with the simple lowerings and kills the generating highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.SimpleRoots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Propagation FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem simple_central (c : Chamber G D) (l : Lines G D)
    (z : Z ∈ skewCentraliser G T) (a : α ∈ nodes G D)
    (h : X ∈ rootSpace G T (-α)) : br Z X = 0 := by
  by_cases n : X = 0
  · rw [n,map_zero]
  have k := root_bracket c.closed z.1 h
  rw [zero_add] at k
  by_contra v
  exact line_nonzero h n (l α a) k v (Edge.skew_zero (c.closed.skew_iff.mp z.2).2 X)

theorem skew_zero (g : Generated G D μ) (top : finrank ℝ (hSpace T μ) = 1)
    (l : Lines G D) : skewCentraliser G T = ⊥ := by
  apply bot_unique
  intro Z z
  have t : cyclic G (hSpace T μ) ≤ Z.toLinearMap.ker := by
    refine simple_suffices g.toChamber g.highest
      (fun _ m => WallLine.neutral_line z.1 (g.closed.skew_iff.mp z.2).2 top m) ?_
    intro α a X h x hx
    change Z (X x) = 0
    rw [apply_br (simple_central g.toChamber l z a h),show Z x = 0 from hx,map_zero,zero_add]
    rfl
  rw [g.spans] at t
  exact ContinuousLinearMap.ext fun x => t (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ V))

theorem neutral_eq (g : Generated G D μ) (top : finrank ℝ (hSpace T μ) = 1)
    (l : Lines G D) : rootSpace G T 0 = T := by
  rw [← g.torus.neutral_sum g.closed g.polar,skew_zero g top l,sup_bot_eq]

theorem self_central (c : Chamber G D) (eq : rootSpace G T 0 = T)
    (x : X ∈ derived (alg G)) (h : ∀ Y ∈ T ⊓ derived (alg G), br X Y = 0) : X ∈ T := by
  rw [← eq]
  have u := closed_alg c.closed
  have v := stable_alg c.closed c.polar
  refine mem_neutral.mpr ⟨u.ideal.le x,fun Y y => ?_⟩
  obtain ⟨A,a,B,b,rfl⟩ := Submodule.mem_sup.mp ((c.torus.split c.closed c.polar).ge y)
  rw [map_add,br_skew X A,((mem_centre u v).mp a.1).2 X (u.ideal.le x),h _ b,neg_zero,add_zero]

end QINilpotent.PaperII.SimpleRoots
