module

public import QINilpotent.PaperI.OrderedPhysical.Hypotheses
public import QINilpotent.PaperI.OrderedPhysical.Theorem

/-! Choose common lifts of the first marking. The transport powers
apply to the lifts since all lifts of a radical vector belong to the
distinguished physical subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical ENNReal
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}

omit [FiniteDimensional ℝ L] in
theorem choose_data (C : CentralFiltration e c) (step : c ≤ k) (pos : 0 < k)
    (F : Transport.Frame T ι) (red : Reduced T)
    (onD : e.matches D N) (onJ : e.matches J (N ⊓ (radical T).comap P))
    (onto : Function.Surjective (P.comp N.subtype))
    (raw : ∀ l X, RayPower e (fun g p => size p (f l g)) X 1)
    (rates : Rates T D J (fun l g p => size p (f l g)))
    (ex : NoPrimitive e S N P T F.d f) :
    ∃ b : Data C S F f k, (∀ x, b.lift x ∈ N) ∧ ∀ x, P (b.lift x) = x := by
  choose Y hY using onto
  let lift (x : U) : L := (Y x).val
  have inside (x : U) : lift x ∈ N := (Y x).property
  have mark (x : U) : P (lift x) = x := hY x
  have over (x : U) (hx : x ∈ radical T) : lift x ∈ N ⊓ (radical T).comap P := by
    refine ⟨inside x,?_⟩
    change P (lift x) ∈ radical T
    rwa [mark]
  obtain ⟨t,t₀,t₁,reg⟩ := rates.regular
  obtain ⟨s,s₀,s₁,pas⟩ := rates.passive
  refine ⟨⟨step,pos,lift,red,t,s,t₀,t₁,s₁,fun l x => raw l _,?_,?_,?_,?_⟩,inside,mark⟩
  · exact fun x j => (reg _ (x_regular F j)).ray onD (inside x) t₀
  · exact fun x hx j => (pas _ (x_regular F j)).ray onJ (over x hx) s₀
  · exact fun x hx l hl a ha =>
      (rates.measured l hl a ha).ray onJ (over x hx) (by linarith)
  exact fun j p => x_nonzero F j (ex _ (inside _) (mark F.d) _ (x_regular F j) p)

end Ordered

end QINilpotent.PaperI
