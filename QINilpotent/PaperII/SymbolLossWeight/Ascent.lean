module

public import QINilpotent.PaperII.SymbolLossWeight.Peaks

/-! Ascending from any nontrivial relation to a highest one cannot increase its loss. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {g : Generated (fullGroup H.horizontal) Y μ}

def InfStable (R : Cohomology H 1 q M) (E : Submodule ℝ M) :=
  ∀ X ∈ alg (fullGroup H.horizontal), ∀ r ∈ E, R.ρ.d X r ∈ E

variable {E : Submodule ℝ M}

theorem ascent (g : Generated (fullGroup H.horizontal) Y μ) (s : InfStable R E)
    (m : r ∈ E) (t : r ∈ weight (R.ρ.axis T) (label q μ δ)) (a : NontrivialOn R r) :
    ∃ κ, δ-κ ∈ cone H Y ∧ ∃ z ∈ E, Peak R Y μ κ z := by
  let A := {κ | δ-κ ∈ cone H Y ∧ ∃ z ∈ E,
    z ∈ weight (R.ρ.axis T) (label q μ κ) ∧ NontrivialOn R z}
  have d : δ-δ ∈ cone H Y := by rw [sub_self]; exact (cone H Y).zero_mem
  have n : A.Nonempty := ⟨δ,d,r,m,t,a⟩
  have fin : A.Finite := by
    have f := (weight_finite (R.ρ.diagonal g.closed g.torus).1).preimage
      (label_inj q μ).injOn
    refine f.subset ?_
    rintro θ ⟨_,v,_,x,b⟩
    change label q μ θ ∈ Roots.weights (R.ρ.axis T)
    exact Roots.mem_weights.mpr ⟨v,x,NontrivialOn.ne b⟩
  obtain ⟨κ,⟨c,z,b,w,k⟩,l⟩ := fin.exists_minimalFor (fun κ => κ Y) _ n
  refine ⟨κ,c,z,b,w,killed g ?_,k⟩
  intro α h X x
  by_contra v
  have t : κ - α ∈ A := by
    have u : δ-(κ-α) ∈ cone H Y := by
      rw [show δ-(κ-α) = (δ-κ)+α by abel]
      exact (cone H Y).add_mem c (AddSubmonoid.subset_closure h)
    refine ⟨u,_,s _ x.1 _ b,?_,NontrivialOn.of_root g x (ne_of_positive h.1) v⟩
    rw [show label q μ (κ-α) = label q μ κ + α by unfold label; abel]
    exact Rep.shift g.torus g.closed x w
  have e : (κ-α) Y < κ Y := by rw [LinearMap.sub_apply]; exact sub_lt_self _ h.1.1
  exact e.not_ge (l t e.le)

theorem InfStable.orthogonal (s : InfStable R E) (g : Generated (fullGroup H.horizontal) Y μ) :
    InfStable R Eᗮ := by
  intro X x v m
  apply (Submodule.mem_orthogonal E _).mpr
  intro z a
  rw [← ContinuousLinearMap.adjoint_inner_left,← R.ρ.d_adj]
  exact (Submodule.mem_orthogonal E _).mp m _ (s _ (adj_alg g.closed g.polar x) z a)

theorem InfStable.project (s : InfStable R E) (g : Generated (fullGroup H.horizontal) Y μ)
    (t : r ∈ weight (R.ρ.axis T) ν) :
    E.starProjection r ∈ weight (R.ρ.axis T) ν := by
  apply mem_weight_rep.mpr
  intro Z
  have d := g.torus.le Z.property
  have p := s.orthogonal g _ d _ (E.sub_starProjection_mem_orthogonal r)
  rw [map_sub,mem_weight_rep.mp t Z] at p
  have k := (Submodule.starProjection_apply_eq_zero_iff _).mpr p
  rw [map_sub,map_smul,Submodule.starProjection_eq_self_iff.mpr
    (s _ d _ (Submodule.starProjection_apply_mem E r)),sub_eq_zero] at k
  exact k.symm

theorem InfStable.peak (s : InfStable R E) (g : Generated (fullGroup H.horizontal) Y μ)
    (m : r ∈ E) (a : NontrivialOn R r) :
    ∃ δ, ∃ z ∈ E, Peak R Y μ δ z := by
  obtain ⟨X,x,n⟩ := a
  by_contra h
  apply n
  rw [← Submodule.starProjection_eq_self_iff.mpr m]
  have p : r ∈ ⨆ ν, weight (R.ρ.axis T) ν := by
    rw [(R.ρ.diagonal g.closed g.torus).2]
    trivial
  refine Submodule.iSup_induction _ (motive := fun v => R.ρ.d X (E.starProjection v) = 0)
    p ?_ (by rw [map_zero,map_zero]) (by intro v w h k; rw [map_add,map_add,h,k,zero_add])
  · intro ν v t
    by_contra b
    have w : E.starProjection v ∈ weight (R.ρ.axis T) (label q μ (q • μ - ν)) := by
      rw [label,sub_sub_cancel]
      exact s.project g t
    obtain ⟨δ,_,z,u,l⟩ := ascent g s (Submodule.starProjection_apply_mem E v) w ⟨X,x,b⟩
    exact h ⟨δ,z,u,l⟩

end SymbolLoss

end QINilpotent.PaperII
