module

public import QINilpotent.PaperII.SymbolLossWords.Zero

/-! Modulo brackets in the ideal, a word of positive loss has at most one letter outside the highest line. Only its successive brackets with the highest generator can contribute. -/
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

theorem Abelian.word (d : Line Y μ) (b : Atom H Y μ j δ x) (h : Abelian H d φ)
    (n : δ ≠ 0) (t : ∀ v ∈ hSpace T (μ-δ), φ (shift H d j (i v)) = 0) : φ x = 0 := by
  induction b generalizing φ with
  | @start ν v a =>
    rw [sub_sub_cancel] at t
    exact t _ a.weight
  | @next ν v j κ y a b ih =>
    by_cases v0 : μ-ν = 0
    · have m : v ∈ hSpace T μ := (sub_eq_zero.mp v0).symm ▸ a.weight
      rw [v0,zero_add] at n t
      have z := ih h.ad n (fun u c => by
        have e := t u c
        rw [shift_succ] at e
        exact e)
      change φ (e.ad (i d.x) y) = 0 at z
      rw [← d.scalar m,map_smul i,map_smul,smul_apply,map_smul,z,smul_zero]
    by_cases e : κ = 0
    · rcases b.zero g d e with l|⟨rfl,s,l⟩
      · rw [l,map_zero,map_zero]
      rw [e,add_zero,sub_sub_cancel] at t
      have z := t v a.weight
      rw [shift_succ,shift_zero] at z
      rw [l,map_smul,ExpChart.ad_skew H.smooth,map_smul,map_neg,z,neg_zero,smul_zero]
    apply h
    · rw [axis_first,axis_off g d a.weight (sub_ne_zero.mp v0)]
    exact b.axis_zero g d e

theorem node_of_restriction (d : Line Y μ) (k : R.Highest Y μ δ w)
    (t : NoHigher H Y μ 1 q δ) (z : ¬ R.Restricted d δ w) :
    δ ∈ nodes (fullGroup H.horizontal) Y := by
  by_contra v
  obtain ⟨P⟩ := projection g.polar (kernel_stable H 1)
  obtain ⟨ℓ,r⟩ := divides g P k z
  obtain ⟨B,h,_,l⟩ := r.witness g k
  have b : B ≠ 0 := by
    intro u
    rw [u,map_zero,map_zero] at l
    exact l rfl
  have a := two_minimum g h b
  have n := loss_nonzero g d h b
  obtain ⟨m,hm⟩ : ∃ m : ℕ, q = m+1 := ⟨q-1,by omega⟩
  subst q
  apply l
  refine atom_one g (cap_degree g d h) ℓ.ker ?_
  intro j κ x y s e
  subst κ
  exact Abelian.word g d y (r.closed g).abelian n
    (fun _ b => r.letter g k t (by omega) b n v)

theorem relation [IsIsometricSMul G G] (d : Line Y μ) (bad : ¬ globalAffinity D)
    (t : Peak R Y μ δ r) (high : NoHigher H Y μ 1 q δ) :
    δ ∈ nodes (fullGroup H.horizontal) Y := by
  obtain ⟨κ,a,f,w,k,b⟩ := obstruction g d bad t high
  exact f (node_of_restriction g d k a b)

end SymbolLoss

end QINilpotent.PaperII
