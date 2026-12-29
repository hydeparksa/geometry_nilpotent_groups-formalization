module

public import QINilpotent.PaperII.ZeroGram.Triples

/-! Positive simple coordinates give a loss of full support on the marked face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] [Fintype ι] {a b₁ : Option ι → ℤ}
    {o : ι}

theorem loss_full (p : ∀ i, 0 < a i) : Wall.Full (Set.range d.root) (d.loss a) := by
  refine ⟨d.loss_mem (fun i => (p i).le),?_⟩
  rintro _ ⟨j,rfl⟩
  have t : 0 ≤ a - Serre.unit (some j) := by
    intro i
    have := p i
    simp only [Pi.zero_apply,Pi.sub_apply,Serre.unit,Pi.single_apply]
    split <;> omega
  refine ⟨_,d.loss_mem t,?_⟩
  have h := d.move_down (a - Serre.unit (some j)) j
  rw [sub_add_cancel,character,character,
    show (a - Serre.unit (some j) : Option ι → ℤ) none = a none by simp [Serre.unit],
    ← sub_eq_add_neg,← sub_add_eq_sub_sub,add_comm (d.loss (a - Serre.unit (some j)))] at h
  exact sub_right_inj.mp h

def Hits (a : Option ι → ℤ) := d.character a ∈ adjointWeights M T

theorem reflect_hit (h : d.Hits a) (o : ι) :
    d.Hits (Serre.reflect d.matrix (some o) a) := by
  rw [Hits,d.reflection]
  exact Path.mirror_root d.toChamber (d.node o).1 h

theorem impossible (f : Frame M D μ x) (h : o = l ∨ d.matrix.entry (some o) (some l) = 0) :
    ¬d.Hits (Serre.unit (some o) + Serre.unit (some l)) := by
  rw [Hits,d.add,d.single,d.single,← neg_add]
  rcases h with rfl|e
  · exact f.reduced (d.node _)
  apply f.no_sum (d.node _) (d.node _)
  rw [evaluate (d.ne o),← d.old_entry,e,Int.cast_zero,zero_mul]

end Listing

end QINilpotent.PaperII.Higher
