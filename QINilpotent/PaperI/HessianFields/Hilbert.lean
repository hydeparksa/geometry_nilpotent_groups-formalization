module

public import QINilpotent.PaperI.HessianFields.Fields

/-! A continuously varying scalar field defines a canonical Hilbert-valued function. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace G] {f g : G → Ω → ℝ}

namespace Varies

theorem all (h : Varies μ f) (x : G) : HasMoments μ (f x) := (h x LinearMap.id).target

noncomputable def field (h : Varies μ f) (x : G) : Hilbert μ :=
  (h.all x 2 (by simp)).toLp _

theorem ae (h : Varies μ f) (x : G) : ⇑(h.field x) =ᵐ[μ] f x := MemLp.coeFn_toLp _

theorem regular (h : Varies μ f) : Areas.Regular h.field :=
  fun x => (h x LinearMap.id).congr (Eventually.of_forall fun t => (h.ae t).symm)
    (h.ae x).symm

theorem continuous (h : Varies μ f) : Continuous h.field := h.regular.continuous

theorem congr_field (h : Varies μ f) (j : Varies μ g)
    (e : ∀ x, f x =ᵐ[μ] g x) : h.field = j.field := by
  funext x
  exact Lp.ext ((h.ae x).trans ((e x).trans (j.ae x).symm))

theorem derivative (h : Varies μ f) (j : Varies μ g) (x : G) (a : ℝ → G)
    (hd : Rate μ (fun t => f (a t)) (f x) (g x)) :
    HasDerivAt (fun t => h.field (a t)) (j.field x) 0 :=
  hd.origin (fun _ => h.ae _) (j.ae x)

end Varies

end QINilpotent.PaperI.Powers
