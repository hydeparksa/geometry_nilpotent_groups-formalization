module

public import QINilpotent.PaperI.TransportPositive.List
public import QINilpotent.PaperI.TransportForms.Tensor

/-! The algebraic conclusion of Paper I, Proposition positive. Once transport has killed the mixed rows of the trace lists, two radical inputs vanish and the passive family contains a definite form. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}
variable [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L] {J : Submodule ℝ L}
    {m : L →ₗ[ℝ] U} {B : Submodule ℝ U} {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ L] in
theorem mixed_zero (z : mixed T B = ⊥) {x y : U} (hx : x ∈ B) (hy : y ∈ B)
    (v : U) : T.T x v y = 0 := by
  have p := mixed_row T B hx hy
  rw [z,Submodule.mem_bot] at p
  exact LinearMap.congr_fun p v

omit [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L] [Fintype ι] in
theorem stable_extension (h : Compatible T ρ)
    (v : ι → U) (hv : ∀ a i, ρ a (v i) ∈ radical T) :
    Stable ρ (radical T ⊔ Submodule.span ℝ (Set.range v)) := by
  intro a x hx
  have p : radical T ⊔ Submodule.span ℝ (Set.range v) ≤ (radical T).comap (ρ a) := by
    refine sup_le (fun _ hz => h.regular a _ hz) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact hv a i
  exact (le_sup_left : radical T ≤ radical T ⊔ Submodule.span ℝ (Set.range v)) (p hx)

theorem TraceVanishes.reduced (z : TraceVanishes T ρ J m) (h : Compatible T ρ) :
    Reduced T := by
  obtain ⟨ι,inst,X,hX,cX⟩ := over_radical T J m
  have eq := z _ le_rfl h.regular X hX cX
  exact fun _ hx v _ hy => mixed_zero eq hx hy v

theorem TraceVanishes.positive [FiniteDimensional ℝ U] (z : TraceVanishes T ρ J m)
    (h : Compatible T ρ) (onto : ∀ u, ∃ x ∈ J, m x = u) : ∃ d, Definite T d := by
  rcases h.alternative with p|⟨ι,inst,v,hv,⟨j,hj⟩,fix⟩
  · exact p
  obtain ⟨κ,inst',X,hX,cX⟩ := trace_list onto hv
  have eq := z _ le_sup_left (stable_extension h v fix) X hX cX
  apply (hj ?_).elim
  intro y s hs
  exact mixed_zero eq (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_left (first_le_radical T hs)) y

end QINilpotent.PaperI.Transport
