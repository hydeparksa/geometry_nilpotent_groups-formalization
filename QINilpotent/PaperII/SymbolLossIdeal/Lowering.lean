module

public import QINilpotent.PaperII.SymbolLossIdeal.Shift

/-! A simple lowering of a vector outside the top line is annihilated by the iterated adjoint covector, provided no higher class has smaller loss. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {P : Gauge H 1} {ℓ : Chain L 1 →ₗ[ℝ] ℂ}
  (g : Generated (fullGroup H.horizontal) Y μ)
variable {φ : L →ₗ[ℝ] ℂ}

include g

theorem axis_off (d : Line Y μ) (b : v ∈ hSpace T ν) (a : μ ≠ ν) : d.α v = 0 := by
  have t := (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (g.torus.orthogonal_spaces a.symm b)
  have e : d.α v • d.x = 0 := (d.proj v).symm.trans t
  exact (smul_eq_zero.mp e).resolve_right d.ne

theorem Divides.lowered (h : Divides R P d w ℓ) (t : R.Highest Y μ δ w)
    (u : NoHigher H Y μ 1 q δ) (a : δ-(μ-ν) ∈ cone H Y)
    (b : v ∈ hSpace T ν) (z : μ ≠ ν) (p : q ≤ j+2)
    (m : X ∈ lowering (fullGroup H.horizontal) Y) :
    ℓ (point (shift H d j (i (X v)))) = 0 := by
  have y : axis H d.α (i v) = 0 := by rw [axis_first,axis_off g d b z]
  have o := shift_letter g d (letter_of_weight g b) j
  have k : cap (axis H d.α) 0 (point (shift H d j (i v))) = 0 := by
    rw [point_cap,shift_axis y,zero_smul]
  let J := ((ℓ.comp point).comp (shift H d j)).comp i
  have eq (s : ℝ) : J (flow X s v) = J v := by
    have r := (lowering _ _).smul_mem s m
    have l := h.lower_weight g t u a (point_letter o) k p r
    rw [point_push] at l
    have f := g.closed.exp_mem (raising_le _ _ r)
    obtain ⟨A,b₁,x⟩ := f
    have e : Realises H A (extend H (NormedSpace.exp (s • X))) := x ▸ extend_realises H b₁
    have α := (h.closed g).abelian.transport e (axis_fixed g d r) y j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,l,
      show extend H (NormedSpace.exp (s • X)) (i v) = i (flow X s v) from
        (extend_flow H (raising_le _ _ m) s).first v] at α
    exact α.symm
  have d := (flow_deriv_zero X).clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [map_zero,add_zero] at d
  have a := J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
  change HasDerivAt (fun s => J (flow X s v)) (J (X v)) 0 at a
  simp_rw [eq] at a
  exact a.unique (hasDerivAt_const _ _)

theorem Divides.letter (h : Divides R P d w ℓ) (t : R.Highest Y μ δ w)
    (u : NoHigher H Y μ 1 q δ) (p : q ≤ j+2)
    (b : v ∈ hSpace T (μ-δ)) (n : δ ≠ 0) (m : δ ∉ nodes (fullGroup H.horizontal) Y) :
    ℓ (point (shift H d j (i v))) = 0 := by
  let J := ((ℓ.comp point).comp (shift H d j)).comp i
  suffices Submodule.span ℝ {x | Word (fullGroup H.horizontal) μ
      (nodes (fullGroup H.horizontal) Y) (μ-δ) x} ≤ J.ker from
    this (g.at_weight _ b)
  refine Submodule.span_le.mpr ?_
  intro x z
  have l {ν y} (r : Word (fullGroup H.horizontal) μ (nodes (fullGroup H.horizontal) Y) ν y)
      (e : ν = μ-δ) : y ∈ J.ker := by
    cases r with
    | start => exact (n (sub_eq_self.mp e.symm)).elim
    | @lower ν y α X r a c =>
      have f : δ-(μ-ν) = α := by
        rw [show δ = μ-(ν-α) by rw [e,sub_sub_cancel]]
        abel
      have g' : μ ≠ ν := by
        intro o
        rw [o,sub_self,sub_zero] at f
        exact m (f.symm ▸ a)
      have s : δ-(μ-ν) ∈ cone H Y := f.symm ▸ AddSubmonoid.subset_closure a
      exact h.lowered g t u s r.weight g' p (mem_lowering
        (by rw [LinearMap.neg_apply];exact neg_lt_zero.mpr a.1.1) c)
  exact l z rfl

end SymbolLoss

end QINilpotent.PaperII
