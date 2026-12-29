module

public import QINilpotent.PaperII.ShortJacobi.Theorem
public import QINilpotent.PaperII.ImageGeneration.Last

/-! On the derived algebra plus the horizontal module, the even action is prescribed. Two horizontal vectors bracket by the twisted moment. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule


namespace Coupling
variable (c : ClosedGroup M) (p : PolarGroup M) (g : Reversal M J)

abbrev Space (M : Subgroup (V ≃ₗ[ℝ] V)) := (derived (alg M)) × V

noncomputable def combine (a b : Space M) : Space M :=
  (⟨br a.1.val b.1.val + r M J a.2 b.2,Submodule.add_mem _
    ((closed_alg c).ideal.closed a.1.property b.1.property) (g.r_mem _ _)⟩,
    a.1.val b.2 - b.1.val a.2)

theorem even (a b : Space M) :
    (combine c g a b).1.val = br a.1.val b.1.val + r M J a.2 b.2 := rfl

theorem odd (a b : Space M) :
    (combine c g a b).2 = a.1.val b.2 - b.1.val a.2 := rfl

theorem add_left (a b d : Space M) :
    combine c g (a+b) d = combine c g a d + combine c g b d := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [even,Prod.fst_add,Submodule.coe_add,Prod.snd_add,map_add,LinearMap.add_apply]
    abel
  · simp only [odd,Prod.snd_add,Prod.fst_add,Submodule.coe_add,map_add,add_apply]
    abel

theorem add_right (a b d : Space M) :
    combine c g a (b+d) = combine c g a b + combine c g a d := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [even,Prod.fst_add,Submodule.coe_add,Prod.snd_add,map_add]
    abel
  · simp only [odd,Prod.snd_add,Prod.fst_add,Submodule.coe_add,map_add,add_apply]
    abel

theorem smul_right (t : ℝ) (a b : Space M) :
    combine c g a (t • b) = t • combine c g a b := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change br a.1.val (t • b.1.val) + r M J a.2 (t • b.2) =
      t • (br a.1.val b.1.val + r M J a.2 b.2)
    rw [map_smul,map_smul,smul_add]
  · change a.1.val (t • b.2) - (t • b.1.val) a.2 = t • (a.1.val b.2 - b.1.val a.2)
    rw [map_smul,smul_apply,smul_sub]

include p in
theorem self (a : Space M) : combine c g a a = 0 := by
  have t := g.r_swap c p a.2 a.2
  have w : r M J a.2 a.2 = 0 := by
    apply (smul_eq_zero.mp (show (2:ℝ) • r M J a.2 a.2 = 0 from ?_)).resolve_left two_ne_zero
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp t
  exact Prod.ext (Subtype.ext (show br a.1.val a.1.val + r M J a.2 a.2 = 0 by
    rw [w,br_eq,sub_self,zero_add])) (sub_self _)

end Coupling

end QINilpotent.PaperII.Spherical
