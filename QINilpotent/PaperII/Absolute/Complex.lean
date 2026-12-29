module

public import QINilpotent.PaperII.Absolute.Simple

/-! A real highest line and cyclic generation give irreducibility on the complexification. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {W ι : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {P Q : Submodule ℝ W} {X : ι → W →L[ℝ] W} {x y z w : W}

/-- Complexification in real and imaginary coordinates. Stability under
multiplication by the imaginary unit is the condition involving (-v,u). -/
def AbsolutelySimple (X : ι → W →L[ℝ] W) (P : Submodule ℝ W) :=
  ∀ R : Submodule ℝ (W × W), R ≤ P.prod P →
    (∀ u v, (u,v) ∈ R → (-v,u) ∈ R) →
    (∀ i u v, (u,v) ∈ R → (X i u,X i v) ∈ R) →
    (∀ i u v, (u,v) ∈ R → (((X i)†) u,((X i)†) v) ∈ R) →
    R ≠ ⊥ → R = P.prod P

namespace SimpleTop
variable (h : SimpleTop X P x)
include h

theorem absolute : AbsolutelySimple X P := by
  intro R m J l r b
  let U := R.comap (LinearMap.inl ℝ W W)
  have k : U ≤ P := fun u t => (m (show (u,0) ∈ R from t)).1
  have v : ∀ i, X i ∈ preserving U := by
    intro i u t
    have d := l i u 0 t
    rw [map_zero] at d
    exact d
  have a : ∀ i, (X i)† ∈ preserving U := by
    intro i u t
    have d := r i u 0 t
    rw [map_zero] at d
    exact d
  have f : U ≠ ⊥ := by
    intro e
    have zero {u : W} (p : (0,u) ∈ R) : u = 0 := neg_eq_zero.mp (e.le (J _ _ p))
    let S := R.map (LinearMap.fst ℝ W W)
    have sub : S ≤ P := by
      rintro _ ⟨y,t,rfl⟩
      exact (m t).1
    have t : ∀ i, (X i)† ∈ preserving S := by
      rintro i _ ⟨⟨u,v⟩,w,rfl⟩
      exact ⟨_,r i u v w,rfl⟩
    obtain ⟨⟨u,v⟩,w,n⟩ := (Submodule.ne_bot_iff _).mp b
    have p : u ≠ 0 := by
      rintro rfl
      exact n (Prod.ext rfl (zero w))
    obtain ⟨⟨z,y⟩,o,s⟩ := h.hit sub t ((Submodule.ne_bot_iff _).mpr ⟨u,⟨_,w,rfl⟩,p⟩)
    change z = x at s
    subst z
    have sy (i) : ((X i)†) y = 0 := by
      have g := r i x y o
      rw [h.highest i] at g
      exact zero g
    obtain ⟨c,rfl⟩ := h.unique y (m o).2 sy
    have g : ((1+c^2) • x,0) ∈ R := by
      have eq : ((1+c^2) • x,(0:W)) = (x,c • x) - c • (-(c • x),x) := by
        ext <;> simp [pow_two,add_smul,smul_smul]
      rw [eq]
      exact R.sub_mem o (R.smul_mem _ (J _ _ o))
    exact h.ne ((U.smul_mem_iff (show 1+c^2 ≠ 0 by positivity)).mp g |> e.le)
  have d := h.simple k v a f
  refine le_antisymm m ?_
  rintro ⟨u,w⟩ g
  have y : (u,0) ∈ R := d.le g.1
  have z : (0,w) ∈ R := by simpa using J w 0 (d.le g.2)
  simpa using R.add_mem y z

end SimpleTop

end QINilpotent.PaperII.Higher
