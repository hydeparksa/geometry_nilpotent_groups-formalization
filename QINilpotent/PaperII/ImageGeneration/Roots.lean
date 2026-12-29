module

public import QINilpotent.PaperII.ImageWords.Compare
public import QINilpotent.PaperII.Higher.Frame
public import QINilpotent.PaperII.SymbolLossStatement.Basic

/-! Closure under simple lowerings and their transposes suffices to include every non-neutral root space. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {R : Submodule ℝ (V →L[ℝ] V)} (h : Summit M Y μ x) (c : BracketClosed R)
    (down : ∀ α ∈ nodes M Y, rootSpace M T (-α) ≤ R)
    (up : ∀ α ∈ nodes M Y, ∀ X ∈ rootSpace M T (-α), X† ∈ R)

include h c up in
theorem upper (a : X ∈ raising M Y) : X ∈ R := by
  let P : Submodule ℝ (V →L[ℝ] V) :=
    { carrier := {U | U† ∈ R}
      zero_mem' := by simp
      add_mem' := by intro A B b d; simp only [mem_ofPred_eq,map_add]; exact R.add_mem b d
      smul_mem' := by intro t A b; simp only [mem_ofPred_eq,adj_smul]; exact R.smul_mem t b }
  have closed : BracketClosed P := by
    intro A B b d
    change (br A B)† ∈ R
    rw [br_adj]
    exact c d b
  have t := Diagram.generate h.toChamber closed (fun α m _ l => up α m _ l)
    (h.torus.adj_raising h.closed h.polar a)
  change (X†)† ∈ R at t
  rwa [ContinuousLinearMap.adjoint_adjoint] at t

include h c down up in
theorem all_roots (a : X ∈ rootSpace M T α) (m : α ≠ 0) : X ∈ R := by
  by_cases z : X = 0
  · rw [z]; exact R.zero_mem
  rcases (h.regular.nonzero m a z).lt_or_gt with t|t
  · exact Diagram.generate h.toChamber c down (mem_lowering t a)
  exact upper h c up (mem_raising t a)

include h c down up in
theorem residual_neutral (a : X ∈ alg M) (o : ∀ A ∈ R, frob X A = 0) :
    X ∈ rootSpace M T 0 := by
  apply h.torus.centraliser h.closed h.regular a
  apply frob_zero
  apply h.torus.root_induction h.closed
    (motive := fun Z => frob (br Y.val X) Z = 0) (h.closed.bracket (h.torus.le Y.property) a)
  · intro α U u
    rw [frob_br,h.torus.sym Y.property,u.2 Y,map_smul,smul_eq_mul]
    by_cases ne : α = 0
    · rw [ne,LinearMap.zero_apply,zero_mul]
    rw [o _ (all_roots h c down up u ne),mul_zero]
  · exact map_zero _
  intro A B a b
  rw [map_add,a,b,add_zero]

end QINilpotent.PaperII.Images
