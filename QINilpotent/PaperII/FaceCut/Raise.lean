module

public import QINilpotent.PaperII.FaceCut.Product

/-! A raising preserves the positive subspace. At a neutral weight of strictly positive root value it fixes the vector modulo that subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}

theorem flow_difference {U : W →L[ℝ] W} (h : U ∈ preserving P) (k : U z ∈ P) (t : ℝ) :
    flow U t z - z ∈ P := by
  let f := ContinuousLinearMap.apply ℝ W z
  have g := (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • U))
  rw [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero] at g
  have v := g.map f f.continuous
  rw [map_sub] at v
  apply series_mem v
  intro n
  have l (j : ℕ) : ((t • U)^(j+1)) z ∈ P := by
    induction j with
    | zero => rw [zero_add,pow_one,smul_apply]; exact P.smul_mem t k
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,smul_apply]
      exact P.smul_mem t (h _ ih)
  rw [Function.comp_apply,map_smul]
  exact P.smul_mem _ (l n)

namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem upward (k : 0 < a none) (h : z ∈ s₀.fibre a) (g : 0 < p.score a + (p.height o:ℤ)) :
    m.map (m.ρ.d ((d.lower o)†) z) ∈ d.plus p := by
  rw [m.ρ.d_adj]
  exact s₀.in_plus (a := a - Serre.unit (some o)) (by simpa [Serre.unit] using k)
    (by rw [p.score_up]; exact g) (s₀.mem_fibre.mp (s₀.shift_up k h o))

theorem raising_stable (p : Ramp ι) (o : ι) :
    m.ρ.d ((d.lower o)†) ∈ preserving ((d.plus p).comap m.map.toLinearMap) := by
  let N := ((d.plus p).comap m.map.toLinearMap).comap (m.ρ.d ((d.lower o)†)).toLinearMap
  have f : d.plus p ≤ N.comap m.map.symm.toLinearMap := by
    refine s₀.span_plus ?_
    intro a k g u v
    obtain ⟨z,rfl⟩ := m.map.surjective u
    rw [Submodule.mem_comap,LinearEquiv.coe_toLinearMap,m.map.symm_apply_apply]
    exact s₀.upward k.1 (s₀.mem_fibre.mpr v) (by omega)
  intro z h
  have b : m.map.symm (m.map z) ∈ N := f h
  rwa [m.map.symm_apply_apply] at b

theorem raising_difference (k : 0 < a none) (h : u ∈ s₀.space a)
    (g : 0 < p.score a + (p.height o:ℤ)) (t : ℝ) :
    extend H (flow ((d.lower o)†) t) u - u ∈ d.plus p := by
  obtain ⟨z,rfl⟩ := m.map.surjective u
  have r := (d.raising o).1
  rw [m.intertwine (d.closed.line r t),m.ρ.line d.closed r,← map_sub]
  exact flow_difference (s₀.raising_stable p o) (s₀.upward k (s₀.mem_fibre.mpr h) g) t

end Spectrum

end QINilpotent.PaperII.Higher
