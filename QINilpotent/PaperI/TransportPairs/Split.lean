module

public import QINilpotent.PaperI.TransportPairs.Factor

/-! Separate a skew reading into an inner rectangle and two strips with one regular coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A B : Submodule ℝ U}
variable {X Y : Submodule ℝ (Dual ℝ U)}
    {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}

noncomputable def inward (B : Submodule ℝ U) : U →ₗ[ℝ] U := LinearMap.id - outside B

theorem inward_mem (B : Submodule ℝ U) (x : U) : inward B x ∈ B := inside B x

theorem off_regular (le : radical T ≤ B) (l : Dual ℝ U) :
    l.comp (outside B) ∈ (radical T).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro u hu
  rw [LinearMap.comp_apply,outside_kill (le hu),map_zero]

theorem on_adjusted (le : radical T ≤ B) {l : Dual ℝ U} (hl : l ∈ X) :
    l.comp (inward B) ∈ X ⊔ (radical T).dualAnnihilator := by
  refine Submodule.mem_sup.mpr ⟨l,hl,-l.comp (outside B),Submodule.neg_mem _ (off_regular le l),?_⟩
  apply LinearMap.ext
  intro u
  change l u + -l (outside B u) = l (u - outside B u)
  rw [map_sub,sub_eq_add_neg]

theorem skew_row (T : Triple U ℝ) (i x : U) :
    T.T i x = -(T.T i).flip x := by
  apply LinearMap.ext
  intro y
  exact T.skew i x y

theorem split_pairs [FiniteDimensional ℝ U] {i : U} (le : radical T ≤ B)
    (inner : ∀ y ∈ B, (T.T i).flip y ∈ X) (all : ∀ y, (T.T i).flip y ∈ Y)
    (hh : Pairs C (X ⊔ (radical T).dualAnnihilator) (X ⊔ (radical T).dualAnnihilator))
    (rs : Pairs C (radical T).dualAnnihilator Y)
    (sr : Pairs C (Y ⊔ (radical T).dualAnnihilator) (radical T).dualAnnihilator) :
    T.T i ∈ C := by
  have eq : T.T i = (T.T i).compl₁₂ (inward B) (inward B) +
      (T.T i).comp (outside B) + (T.T i).compl₁₂ (inward B) (outside B) := by
    ext x y
    change T.T i x y = T.T i (x-outside B x) (y-outside B y) +
      T.T i (outside B x) y + T.T i (x-outside B x) (outside B y)
    simp only [map_sub,LinearMap.sub_apply]
    abel
  rw [eq]
  refine C.add_mem (C.add_mem (hh.factor ?_ ?_) (rs.factor ?_ ?_)) (sr.factor ?_ ?_)
  · intro y
    exact on_adjusted le (inner _ (inward_mem B y))
  · intro x
    apply on_adjusted (l := T.T i (inward B x)) le
    rw [skew_row]
    exact X.neg_mem (inner _ (inward_mem B x))
  · intro y
    exact off_regular le ((T.T i).flip y)
  · intro x
    change T.T i (outside B x) ∈ _
    rw [skew_row]
    exact Y.neg_mem (all _)
  · intro y
    exact on_adjusted le (all _)
  · intro x
    exact off_regular le (T.T i (inward B x))

end QINilpotent.PaperI.Transport
