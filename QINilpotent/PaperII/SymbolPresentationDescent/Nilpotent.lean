module

public import QINilpotent.PaperII.SymbolPresentationDescent.Theorem

/-! Descent forces the step bound on the generated target algebra. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {j k r q : ℕ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
open Stratified
variable {f g z : Free (Vec V)}
variable {x y : Vec V}

variable {W : Type*} [LieRing W] [LieAlgebra ℂ W]
    {φ : Vec V →ₗ[ℂ] W} {A : End ℂ W}


open LieModule

noncomputable abbrev generated (φ : Vec V →ₗ[ℂ] W) :=
  LieSubalgebra.lieSpan ℂ W (range φ)

variable {F : Vec L →ₗ[ℂ] W}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
theorem mem_range (m : F.comp (base i) = φ)
    (b : ∀ u v, F (bracketC e u v) = ⁅F u,F v⁆) (y : generated φ) :
    ∃ x, F x = y.val := by
  let S : LieSubalgebra ℂ W := {
    toSubmodule := F.range
    lie_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨_,b x y⟩
  }
  have u : generated φ ≤ S := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_,LinearMap.congr_fun m x⟩
  exact u y.property

theorem lower_series (H : Stratified e D i c) (m : F.comp (base i) = φ)
    (b : ∀ u v, F (bracketC e u v) = ⁅F u,F v⁆) (j : ℕ) :
    (lowerCentralSeries ℂ (generated φ) (generated φ) j).toSubmodule ≤
      (((filtration e i j).baseChange ℂ).map F).comap (generated φ).incl.toLinearMap := by
  induction j with
  | zero =>
    intro y _
    obtain ⟨x,r⟩ := mem_range m b y
    exact ⟨x,mem_base.mpr ⟨H.base _,H.base _⟩,r⟩
  | succ k ih =>
    rw [lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,t,rfl⟩
    obtain ⟨v,a⟩ := mem_range m b x
    obtain ⟨w,h,d⟩ := ih t
    change F w = y.val at d
    have r : bracketC e v w ∈ (filtration e i (k+1)).baseChange ℂ := by
      refine mem_map₂ (b := bracketR e) (P := filtration e i 0) ?_
        (mem_base.mpr ⟨H.base _,H.base _⟩) h
      intro u v p q
      change e.ad u v ∈ filtration e i (k+1)
      simpa only [zero_add] using H.ad_filtration p q
    exact ⟨_,r,by rw [b,a,d];rfl⟩

theorem Extends.lower_zero (h : Extends H φ) :
    lowerCentralSeries ℂ (generated φ) (generated φ) c = ⊥ := by
  obtain ⟨F,m,b⟩ := h
  apply (LieSubmodule.eq_bot_iff _).mpr
  intro x t
  obtain ⟨v,k,a⟩ := lower_series H m b c t
  rw [H.last] at k
  obtain ⟨r,s⟩ := mem_base.mp k
  rw [Submodule.mem_bot] at r s
  have z := expansion v
  rw [r,s,map_zero,smul_zero,add_zero] at z
  exact Subtype.ext (a.symm.trans (by rw [← z,map_zero];rfl))

theorem Extends.nilpotent (h : Extends H φ) : LieRing.IsNilpotent (generated φ) :=
  LieModule.IsNilpotent.mk _ h.lower_zero

end SymbolComplex.Presentation

end QINilpotent.PaperII
