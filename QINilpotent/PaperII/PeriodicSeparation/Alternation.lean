module

public import QINilpotent.PaperII.PeriodicSeparation.Separation

/-! An alternating pair with the indicated simple matrices gives every positive layer, with the original matrix bracket and addition of degrees. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
variable [CharZero K] {f : Evaluation s} {C : LinearMap.BilinForm K L}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : Realisation V A o) (r : R.Independent)
attribute [local instance 100] LieRing.ofAssociativeRing
include R r

structure Identification (D : Pair K L) (f : Evaluation s) (o : ι) where
  layerEquiv : ∀ n : ℤ, 0 < n → (layer K A o n) ≃ₗ[K] D.part n
  applies : ∀ n p x, (layerEquiv n p x).val = f.map x.val

omit R r [Fintype ι] [CharZero K] in
theorem Identification.bracket (t : Identification D f o)
    (p : 0 < n) (q : 0 < m) (x : layer K A o n) (y : layer K A o m) :
    (t.layerEquiv (n+m) (add_pos p q) ⟨⁅x.val,y.val⁆,layer_lie x.property y.property⟩).val =
      ⁅(t.layerEquiv n p x).val,(t.layerEquiv m q y).val⁆ := by
  rw [t.applies,t.applies,t.applies]
  exact f.map.map_lie _ _

variable [FiniteDimensional K L]

theorem identify (h : Model D s o) (f : Evaluation s) (c : D.Scalar) :
    Nonempty (Identification D f o) := by
  let g (n : ℤ) := f.map.toLinearMap.restrict (p := layer K A o n) (q := D.part n)
    (fun _ m => h.image f m)
  have bij (n : ℤ) (p : 0 < n) : Function.Bijective (g n) := by
    constructor
    · intro u v e
      apply Subtype.ext
      exact h.injective R r f c (separates R r f) p u.property v.property
        (congrArg (fun z : D.part n => z.val) e)
    · intro x
      obtain ⟨u,m,e⟩ := h.lift_part f p x.property
      exact ⟨⟨u,m⟩,Subtype.ext e⟩
  exact ⟨fun n p => LinearEquiv.ofBijective (g n) (bij n p),fun _ _ _ => rfl⟩

theorem alternating [IsAlgClosed K] (h : Model D s o) (g : ∀ i, s.H i ≠ 0) :
    Nonempty (Identification D (Evaluation.ofFinite s g) o) :=
  identify R r h _ D.scalar

end QINilpotent.PaperII.PeriodicModel
