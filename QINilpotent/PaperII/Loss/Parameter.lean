module

public import QINilpotent.PaperII.Loss.Band

/-! Choose in each band the Frobenius orthogonal complement
of the operators vanishing on the face. The restriction of this
complement is exactly the allowed space of graph parameters. -/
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

def annihilating (E : Submodule ℝ V) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | ∀ x ∈ E, X x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {A B} a b x h => by change A x + B x = 0; rw [a _ h,b _ h,zero_add]
  smul_mem' := fun r A a x h => by change r • A x = 0; rw [a _ h,smul_zero]

noncomputable def System.kernel (d : System G T W) (j : W) := d.band j ⊓ annihilating (d.row 0)

def System.part (d : System G T W) (j : W) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | X ∈ d.band j ∧ ∀ Y ∈ d.kernel j, frob X Y = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun Y _ => by rw [map_zero,LinearMap.zero_apply]⟩
  add_mem' := fun a b => ⟨Submodule.add_mem _ a.1 b.1,fun Y m => by
    rw [map_add,LinearMap.add_apply,a.2 Y m,b.2 Y m,zero_add]⟩
  smul_mem' := fun r A a => ⟨Submodule.smul_mem _ r a.1,fun Y m => by
    rw [map_smul frob,LinearMap.smul_apply,a.2 Y m,smul_zero]⟩

theorem System.split (d : System G T W) (m : X ∈ d.band j) :
    ∃ Y ∈ d.part j, ∃ Z ∈ d.kernel j, X = Y + Z := by
  obtain ⟨Z,z,e⟩ := frob_projection (d.kernel j) X
  exact ⟨_,⟨Submodule.sub_mem _ m z.1,e⟩,_,z,(sub_add_cancel _ _).symm⟩

theorem System.separate (d : System G T W) (m : X ∈ d.part j) (h : X ∈ annihilating (d.row 0)) :
    X = 0 := frob_zero (m.2 X ⟨m.1,h⟩)

theorem System.restrict_injective (d : System G T W) (m : X ∈ d.part j)
    (n : Y ∈ d.part j) (h : ∀ x ∈ d.row 0, X x = Y x) : X = Y := by
  apply sub_eq_zero.mp
  apply d.separate ((d.part j).sub_mem m n)
  exact fun _ a => sub_eq_zero.mpr (h _ a)

theorem System.part_le (d : System G T W) (j : W) : d.part j ≤ d.band j := fun _ m => m.1

theorem System.part_lower (d : System G T W) (h : j ∈ d.indices) :
    d.part j ≤ lowering G d.direction := (d.part_le _).trans (d.to_lower (d.positive h))

end QINilpotent.PaperII.Loss
