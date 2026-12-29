module

public import QINilpotent.PaperI.HullPatch.Atlas

/-! The local formulae persist in the pointwise closure. Their derivatives at the identity are continuous observables, even if the parameters are not chosen continuously. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

namespace Atlas
variable (A : Atlas L M) (law : smoothLaw e) (out : smoothLaw d)
variable {X : Type*} [TopologicalSpace X] {u : X → L → M}
    (hu : ∀ t, Continuous (fun x => u x t))

include law out hu

theorem closed_projection {T : Set A.Param} (hT : IsClosed T) :
    IsClosed {z : X | ∃ p ∈ T, ∀ t, ‖t‖ ≤ A.radius → u z t = value e d p t} := by
  let _ := A.compact_param
  have hc : IsClosed {z : X × A.Param | ∀ t, ‖t‖ ≤ A.radius → u z.1 t = value e d z.2 t} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun t => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_eq ((hu t).comp continuous_fst) ((cont_value law out t).comp continuous_snd)
  have he := isClosedMap_fst_of_compactSpace _ ((hT.preimage continuous_snd).inter hc)
  convert he using 1
  ext
  simp

theorem derivative_continuous
    (exists_param : ∀ z, ∃ p : A.Param, ∀ t, ‖t‖ ≤ A.radius → u z t = value e d p t) :
    Continuous (fun z => fderiv ℝ (u z) 0) := by
  rw [continuous_iff_isClosed]
  intro T hT
  let R := (fun p : A.Param => fderiv ℝ (value e d p) 0) ⁻¹' T
  have he {z : X} {p : A.Param} (h : ∀ t, ‖t‖ ≤ A.radius → u z t = value e d p t) :
      fderiv ℝ (u z) 0 = fderiv ℝ (value e d p) 0 := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [closedBall_mem_nhds (0:L) A.pos] with t ht
    exact h t (by rwa [mem_closedBall,dist_zero_right] at ht)
  have hr : IsClosed R := hT.preimage (cont_derivative law out)
  convert A.closed_projection law out hu hr using 1
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp⟩ := exists_param z
    exact ⟨p,show fderiv ℝ (value e d p) 0 ∈ T from he hp ▸ hz,hp⟩
  rintro ⟨p,hp,h⟩
  change fderiv ℝ (u z) 0 ∈ T
  rw [he h]
  exact hp

omit hu in
theorem fits_closed [IsTopologicalGroup H] : IsClosed {f | A.Fits e d f} := by
  unfold Fits
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun x => ?_
  have h (t : L) : Continuous (fun f : G → H => d.exp.symm ((f x)⁻¹ * f (x * e.exp t))) :=
    d.exp.symm.continuous.comp ((continuous_apply _).inv.mul (continuous_apply _))
  simpa only [Set.mem_univ,true_and] using A.closed_projection law out
    (u := fun (f : G → H) t => d.exp.symm ((f x)⁻¹ * f (x * e.exp t))) h isClosed_univ

end Atlas

end QINilpotent.PaperI.Hull
