module

public import QINilpotent.PaperII.FirstRow.Highest

/-! Select a simple lowering acting nontrivially on the face.
An active outside node can always be used. -/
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

def Touches (G : Subgroup (V ≃ₗ[ℝ] V)) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (β : T →ₗ[ℝ] ℝ) :=
  ∃ X ∈ rootSpace G T (-β), ∃ x ∈ piece μ J, X x ≠ 0

theorem touches (g : Generated G D μ) (h : piece μ J ≠ ⊤) :
    ∃ β ∈ nodes G D, β ∉ J ∧ Touches G μ J β := by
  by_contra! p
  apply h
  apply top_unique
  rw [← g.whole]
  apply g.minimal (Subset.rfl) (start_le _ _)
  intro α a X m v t
  by_cases b : α ∈ J
  · exact Parabolic.preserves (AddSubmonoid.subset_closure b) m _ t
  have e : X v = 0 := of_not_not fun n => p α a b ⟨X,m,v,t,n⟩
  rw [e]
  exact Submodule.zero_mem _

theorem active_touches (g : Generated G D μ) (a : β ∈ active G D μ)
    (J : Set (T →ₗ[ℝ] ℝ)) : Touches G μ J β := by
  obtain ⟨x,m,n⟩ := mem_weights.mp g.highest.occurs
  obtain ⟨X,b,k⟩ := mem_adjointWeights.mp a.1.2
  exact ⟨_,b,_,start_le _ _ m,g.move g.highest a b k m n⟩

theorem whole_step (o : Outside G D J H) (m : ξ ∈ AddSubmonoid.closure (nodes G D)) :
    ξ H = 0 ∨ 1 ≤ ξ H := by
  induction m using AddSubmonoid.closure_induction with
  | mem α a =>
    by_cases b : α ∈ J
    · exact Or.inl (o.vanish _ b)
    exact Or.inr (o.unit _ a b).ge
  | zero => exact Or.inl rfl
  | add α β _ _ a b =>
    rw [LinearMap.add_apply]
    rcases a with r|r <;> rcases b with s|s
    · left; rw [r,s,zero_add]
    all_goals right; linarith

theorem first (g : Generated G D μ) (o : Outside G D J H) (b : β ∈ nodes G D)
    (n : β ∉ J) (t : Touches G μ J β) :
    let d := Loss.quotient g o
    d.row (d.label β) ≠ ⊥ ∧ ∃ a : d.indices, a.val = d.label β ∧ First d a := by
  intro d
  have k : d.height (d.label β) = 1 := (d.eval β).trans (o.unit _ b n)
  have q : d.row (d.label β) ≠ ⊥ := by
    obtain ⟨X,m,v,w,u⟩ := t
    rw [← quotient_row g o] at w
    exact (d.row _).ne_bot_iff.mpr ⟨_,d.first_row (d.in_band m (by rw [neg_neg])) w,u⟩
  have j := of_not_not fun z => q (d.missing (show 0 < d.height (d.label β) by rw [k]; exact zero_lt_one) z)
  refine ⟨q,⟨_,j⟩,rfl,?_⟩
  rintro ⟨a,p⟩
  change d.height (d.label β) ≤ d.height a
  obtain ⟨_,ν,m,rfl⟩ := d.index.mp p
  rw [k,d.eval]
  exact (whole_step o (g.loss m)).resolve_left (fun f => (d.positive p).ne' ((d.eval _).trans f))

end QINilpotent.PaperII.FirstRow
