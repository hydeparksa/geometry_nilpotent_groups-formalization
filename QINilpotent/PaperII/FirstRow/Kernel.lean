module

public import QINilpotent.PaperII.FirstRow.Internal

/-! The graph kernel condition in the ambient space.
Its validity at one vector is preserved under internal flows. -/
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

def inside (d : System G T W) (j : W) (x : V) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {Y | ∀ v ∈ d.row 0, ∃ Z ∈ d.band j, Z x = Y v}
  zero_mem' := fun _ _ => ⟨0,Submodule.zero_mem _,rfl⟩
  add_mem' := by
    intro A B a b v m
    obtain ⟨Y,y,s⟩ := a v m
    obtain ⟨Z,z,t⟩ := b v m
    exact ⟨Y+Z,Submodule.add_mem _ y z,congrArg₂ (· + ·) s t⟩
  smul_mem' := by
    intro c A a v m
    obtain ⟨Y,y,s⟩ := a v m
    exact ⟨c • Y,Submodule.smul_mem _ c y,congrArg (c • ·) s⟩

def Good (d : System G T W) (j : W) (x : V) : Prop :=
  ∀ Y ∈ d.band j, Y ∈ inside d j x → Y ∈ annihilating (d.row 0)

theorem Good.kernel (v : d.row 0) (h : Good d j v.val) : GraphLabel.Kernel (maps d j) v := by
  rintro _ ⟨Y,m,rfl⟩ a
  have b : Y ∈ inside d j v.val := by
    intro z t
    obtain ⟨_,⟨Z,n,rfl⟩,e⟩ := a ⟨z,t⟩
    change restriction d j Z v = _ at e
    exact ⟨_,n,(value n v).symm.trans ((congrArg Subtype.val e).trans (value m _))⟩
  apply ContinuousLinearMap.ext
  intro z
  exact Subtype.ext ((value m z).trans (h Y m b _ z.property))

omit [FiniteDimensional ℝ V] in
theorem reverse (X Y : V →L[ℝ] V) (x : V) (s : ℝ) :
    turn X Y (-s) x = flow X (-s) (Y (flow X s x)) := by
  rw [turn,neg_neg]
  rfl

theorem Good.flow (h : Good d j x) (t : Internal d X) (s : ℝ) :
    Good d j (Variation.flow X s x) := by
  intro Y m a z p
  have b : turn X Y (-s) ∈ inside d j x := by
    intro v w
    obtain ⟨Z,n,e⟩ := a _ (preserves_flow t.row s _ w)
    exact ⟨_,t.conjugate n (-s),by rw [reverse,reverse,e]⟩
  have r := h _ (t.conjugate m (-s)) b _ (preserves_flow t.row (-s) _ p)
  rw [reverse,flow_inverse] at r
  exact (flow_inverse X s (Y z)).symm.trans (by rw [r,map_zero])

end QINilpotent.PaperII.FirstRow
