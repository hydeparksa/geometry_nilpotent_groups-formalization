module

public import QINilpotent.PaperII.FirstRow.Graph

/-! Internal roots act on every band and on the corresponding
space of graph parameters. Integrate the action inside the band. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W} {u : d.indices}

structure Internal (d : System G T W) (X : V →L[ℝ] V) : Prop where
  row : X ∈ preserving (d.row 0)
  band : ∀ {j Y}, Y ∈ d.band j → br X Y ∈ d.band j

theorem internal (a : X ∈ rootSpace G T α) (m : d.label α = 0) : Internal d X := by
  constructor
  · intro x h
    exact d.first_row (d.in_band a (by rw [map_neg,m,neg_zero])) h
  intro j Y n
  refine Submodule.iSup_induction _ (motive := fun Z => br X Z ∈ d.band j) n ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro β Z h
    apply d.in_band (root_bracket d.closed a h)
    rw [neg_add,map_add,map_neg,m,neg_zero,zero_add,β.property]
  intro A B p q
  rw [map_add]
  exact Submodule.add_mem _ p q

theorem Internal.part (h : Internal d X) (k : Internal d (X†))
    (y : Y ∈ d.part j) : br X Y ∈ d.part j := by
  refine ⟨h.band y.1,fun Z m => ?_⟩
  rw [frob_br]
  apply y.2
  refine ⟨k.band m.1,fun z t => ?_⟩
  change (X†) (Z z) - Z ((X†) z) = 0
  rw [m.2 _ t,map_zero,m.2 _ (k.row z t),sub_zero]

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Submodule ℝ E} (B : E →ₗ[ℝ] E)
    (h : ∀ z ∈ S, B z ∈ S) (v : S) :
    ∃ f : ℝ → E, f 0 = v.val ∧ (∀ t, HasDerivAt f (B (f t)) t) ∧ ∀ t, f t ∈ S := by
  let L : S →L[ℝ] S := (B.restrict h).toContinuousLinearMap
  refine ⟨fun t => (flow L t v).val,by simp only [flow_zero,ContinuousLinearMap.id_apply],?_,fun t => (flow L t v).property⟩
  intro t
  have q := (flow_deriv L t).clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at q
  exact (S.subtypeL.hasFDerivAt (x := flow L t v)).comp_hasDerivAt t q

theorem Internal.conjugate (h : Internal d X) (y : Y ∈ d.band j) (s : ℝ) :
    turn X Y s ∈ d.band j := by
  obtain ⟨f,a,b,p⟩ := solution (br X) (fun _ m => h.band m) (⟨Y,y⟩ : d.band j)
  rw [moving (A := Y) a b]
  exact p s

end QINilpotent.PaperII.FirstRow
