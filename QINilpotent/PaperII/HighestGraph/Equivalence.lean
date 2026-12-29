module

public import QINilpotent.PaperII.HighestGraph.Invariance

/-! Every vector comes from a word combination. The graph therefore gives an equivalence with the model, with the highest vector prescribed exactly. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}
namespace Frame
variable (f : Frame P U q) (d : Data M D α U) (h : Summit M D μ x) (t : μ (coroot α) = q)

include h in
theorem right (y : V) : ∃ a, (a,y) ∈ f.graph d x := by
  let N := (f.graph d x).map (LinearMap.snd ℝ E V)
  have incl : ∀ y, y ∈ N := by
    intro v
    have j : v ∈ Submodule.span ℝ (vectors M μ (nodes M D)) := by rw [h.words]; trivial
    apply (show Submodule.span ℝ (vectors M μ (nodes M D)) ≤ N from ?_) j
    apply Submodule.span_le.mpr
    rintro y ⟨β,w⟩
    induction w with
    | start r =>
      obtain ⟨s,rfl⟩ := h.scalar r
      exact N.smul_mem s ⟨_,f.start (x := x) d,rfl⟩
    | @lower ν z γ X _ c p ih =>
      have u : γ ∈ positive M D := c.1
      rw [d.single,Set.mem_singleton_iff] at u
      rw [u,← d.range] at p
      obtain ⟨v,rfl⟩ := p
      obtain ⟨b,g,rfl⟩ := ih
      exact ⟨_,f.down d v g,rfl⟩
  obtain ⟨⟨a,z⟩,g,rfl⟩ := incl y
  exact ⟨a,g⟩

include h t in
theorem unique (g : (a,y) ∈ f.graph d x) (k : (b,y) ∈ f.graph d x) : a = b := by
  have r : (a-b,y-y) ∈ f.graph d x := (f.graph d x).sub_mem g k
  rw [sub_self] at r
  exact sub_eq_zero.mp (f.kernel d h t r)

noncomputable def model : V →ₗ[ℝ] P.P :=
  let v (y : V) := (f.right d h y).choose
  let g (y : V) : (v y,y) ∈ f.graph d x := (f.right d h y).choose_spec
  { toFun := fun y => ⟨v y,f.left d (g y)⟩
    map_add' := fun y z => Subtype.ext (f.unique d h t (g (y+z)) ((f.graph d x).add_mem (g y) (g z)))
    map_smul' := fun s y => Subtype.ext (f.unique d h t (g (s • y)) ((f.graph d x).smul_mem s (g y))) }

theorem model_graph (y : V) : ((f.model d h t y).val,y) ∈ f.graph d x :=
  (f.right d h y).choose_spec

theorem intertwines (g : (a,y) ∈ f.graph d x) : (f.model d h t y).val = a :=
  f.unique d h t (f.model_graph d h t y) g

theorem bijective : Function.Bijective (f.model d h t) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y e
    have g := f.model_graph d h t y
    rw [e] at g
    change (0,y) ∈ f.graph d x at g
    have z : y ∈ Submodule.span ℝ (vectors M μ (nodes M D)) := by rw [h.words]; trivial
    suffices ∀ v, v ∈ Submodule.span ℝ (vectors M μ (nodes M D)) →
        ∀ w, (0,w) ∈ f.graph d x → ⟪v,w⟫ = 0 from
      inner_self_eq_zero (𝕜 := ℝ) |>.mp (this y z y g)
    intro v m
    induction m using Submodule.span_induction with
    | mem v p =>
      obtain ⟨β,l⟩ := p
      induction l with
      | start r =>
        intro w k
        obtain ⟨s,rfl⟩ := h.scalar r
        rw [real_inner_smul_left]
        exact mul_eq_zero_of_right _ (f.orthogonal d h t k)
      | @lower ν z γ X _ c p ih =>
        intro w k
        have u : γ ∈ positive M D := c.1
        rw [d.single,Set.mem_singleton_iff] at u
        rw [u,← d.range] at p
        obtain ⟨a,rfl⟩ := p
        have r := f.up d h t a k
        rw [act_apply,lie_zero] at r
        rw [← ContinuousLinearMap.adjoint_inner_right]
        exact ih _ r
    | zero => simp
    | add _ _ _ _ i j => exact fun w k => by rw [inner_add_left,i w k,j w k,zero_add]
    | smul _ _ _ i => exact fun w k => by rw [real_inner_smul_left,i w k,mul_zero]
  · intro a
    obtain ⟨y,g⟩ := f.onto d h t a.property
    exact ⟨y,Subtype.ext (f.intertwines d h t g)⟩

end Frame

end QINilpotent.PaperII.RankOne
