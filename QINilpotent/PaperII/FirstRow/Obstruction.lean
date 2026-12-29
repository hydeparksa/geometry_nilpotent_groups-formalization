module

public import QINilpotent.PaperII.FirstRow.Basis

/-! The failure of the graph kernel test provides an operator
in the fixed complement of the annihilator. The obstruction is stable
under all internal elements preserving the line through the test point. -/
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

def obstruction (d : System G T W) (j : W) (x : V) :=
  d.part j ⊓ inside d j x

theorem obstruction_ne (h : ¬ Good d j x) : obstruction d j x ≠ ⊥ := by
  intro b
  apply h
  intro Y m a
  obtain ⟨A,u,B,v,rfl⟩ := d.split m
  have z : A ∈ obstruction d j x := by
    refine ⟨u,fun w t => ?_⟩
    obtain ⟨Z,k,e⟩ := a w t
    change Z x = A w + B w at e
    rw [v.2 _ t,add_zero] at e
    exact ⟨_,k,e⟩
  rw [b,Submodule.mem_bot] at z
  rw [z,zero_add]
  exact v.2

theorem Internal.stable (h : Internal d X) (k : Internal d (X†))
    (p : X x = r • x) (m : Y ∈ obstruction d j x) :
    br X Y ∈ obstruction d j x := by
  refine ⟨h.part k m.1,fun v t => ?_⟩
  obtain ⟨A,a,e⟩ := m.2 v t
  obtain ⟨B,b,f⟩ := m.2 _ (h.row v t)
  refine ⟨br X A + r • A - B,Submodule.sub_mem _
    (Submodule.add_mem _ (h.band a) (Submodule.smul_mem _ _ a)) b,?_⟩
  change X (A x) - A (X x) + r • A x - B x = X (Y v) - Y (X v)
  rw [p,map_smul,sub_add_cancel,e,f]

theorem torus (d : System G T W) (H : T) : Internal d H.val :=
  internal (α := 0) ⟨d.torus.le H.property,fun Z => by
    rw [d.torus.comm Z.property H.property,LinearMap.zero_apply,zero_smul]⟩ (map_zero _)

theorem invariant (m : x ∈ hSpace T μ) (H : T) (a : Y ∈ obstruction d j x) :
    br H.val Y ∈ obstruction d j x := by
  apply (torus d H).stable _ (mem_hSpace.mp m H) a
  rw [d.torus.sym H.property]
  exact torus d H

end QINilpotent.PaperII.FirstRow
