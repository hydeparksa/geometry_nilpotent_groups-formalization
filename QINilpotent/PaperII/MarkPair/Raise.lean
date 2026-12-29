module

public import QINilpotent.PaperII.MarkPair.Force

/-! Elementary reflection and root tests for simple nodes. -/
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

namespace Frame
variable (f : Frame M D μ x)
include f

theorem reflect_one (a : α ∈ nodes M D) (v : ν ∈ hWeights T) (r : ν (coroot α) = 1) :
    ν - α ∈ hWeights T := by
  simpa only [mirror,r,one_smul] using mirror_weight f.toChamber a.1 v

theorem no_sum (a : α ∈ nodes M D) (g : β ∈ nodes M D) (o : β (sharp T α) = 0) :
    -(α+β) ∉ adjointWeights M T := by
  intro b
  obtain ⟨X,p,n⟩ := mem_adjointWeights.mp a.1.2
  obtain ⟨Z,h,m⟩ := mem_adjointWeights.mp b
  have t := raised f.toChamber p h
  rw [add_sub_cancel_left] at t
  have w := raise_ne f.toChamber p h n m
    (by rw [LinearMap.add_apply,o,add_zero]; exact sharp_pos (ne_of_positive a.1))
  have z := orthogonal_nodes f.toChamber a g o p t
  have k := frob_br X (br (X†) Z) Z
  rw [z,map_zero,LinearMap.zero_apply] at k
  exact (frob_pos w).ne k

theorem simple_square (a : α ∈ nodes M D) (r : μ (coroot α) = 1) (u : UnitLowering M α X) :
    X (X x) = 0 := by
  obtain ⟨k,t,_,w⟩ := u.length f.toChamber (ne_of_positive a.1)
    (mem_hSpace.mp f.top (coroot α)) (Wall.raise_zero f.toChamber f.highest a.1.1 u.1 f.top)
    f.nonzero
  have e : k = 1 := by exact_mod_cast t.symm.trans r
  subst k
  rw [show 1+1 = (2:ℕ) from rfl,pow_two,mul_apply_eq_comp] at w
  exact w

theorem minimal_by_lines (j : J ⊆ nodes M D) (p : x ∈ E)
    (v : ∀ α ∈ J, ∃ X, UnitLowering M α X ∧ X ∈ preserving E) : piece μ J ≤ E := by
  apply f.minimal j
  · intro y h
    obtain ⟨r,rfl⟩ := f.scalar h
    exact E.smul_mem _ p
  intro α a X h
  obtain ⟨Y,u,b⟩ := v α a
  obtain ⟨r,rfl⟩ := Edge.line_smul u.1 u.ne (f.lines (j a)) h
  exact Submodule.smul_mem _ _ b

end Frame

end QINilpotent.PaperII.Higher
