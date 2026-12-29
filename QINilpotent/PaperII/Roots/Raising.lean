module

public import QINilpotent.PaperII.Roots.Regular

/-! The raising and lowering spaces. Each is a Lie subalgebra and the
transpose interchanges them. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

def raising (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Submodule ℝ (V →L[ℝ] V) :=
  ⨆ α : {α : T →ₗ[ℝ] ℝ // 0 < α D}, rootSpace G T α.val

abbrev lowering (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) := raising G (-D)

theorem raising_le (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : raising G D ≤ alg G :=
  iSup_le fun _ => root_le _ _ _

theorem mem_raising (h : 0 < α D) (a : X ∈ rootSpace G T α) : X ∈ raising G D :=
  Submodule.mem_iSup_of_mem (⟨α,h⟩ : {α : T →ₗ[ℝ] ℝ // 0 < α D}) a

theorem mem_lowering (h : α D < 0) (a : X ∈ rootSpace G T α) : X ∈ lowering G D :=
  mem_raising (by rw [map_neg]; exact neg_pos.mpr h) a

theorem raising_induction {motive : ∀ X, X ∈ raising G D → Prop}
    (mem : ∀ (α : T →ₗ[ℝ] ℝ) (h : 0 < α D) (Y) (y : Y ∈ rootSpace G T α),
      motive Y (mem_raising h y))
    (zero : motive 0 (Submodule.zero_mem _))
    (add : ∀ Y Z (y : Y ∈ raising G D) (z : Z ∈ raising G D), motive Y y → motive Z z →
      motive (Y+Z) (Submodule.add_mem _ y z)) (x : X ∈ raising G D) : motive X x :=
  Submodule.iSup_induction' _ (motive := motive) (fun α => mem α.val α.property) zero add x

theorem Torus.adj_raising (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (x : X ∈ raising G D) : X† ∈ lowering G D := by
  induction x using raising_induction with
  | mem α h Y y =>
    exact mem_lowering (by rw [LinearMap.neg_apply]; exact neg_lt_zero.mpr h) (t.adj_root hg p y)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v

theorem Torus.adj_lowering (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (x : X ∈ lowering G D) : X† ∈ raising G D := by
  simpa only [lowering,neg_neg] using t.adj_raising hg p x

theorem raising_closed (hg : ClosedGroup G) (D : T) : BracketClosed (raising G D) := by
  intro X Y x y
  induction x using raising_induction with
  | zero => rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add A B _ _ u v => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ u v
  | mem α h A a =>
    induction y using raising_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add B C _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
    | mem β k B b =>
      exact mem_raising (by rw [LinearMap.add_apply]; exact add_pos h k) (root_bracket hg a b)

theorem raising_neutral (hg : ClosedGroup G) (x : X ∈ rootSpace G T 0) (y : Y ∈ raising G D) :
    br X Y ∈ raising G D := by
  induction y using raising_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add B C _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
  | mem β k B b => exact mem_raising (by rw [zero_add]; exact k) (root_bracket hg x b)

end QINilpotent.PaperII.Roots
