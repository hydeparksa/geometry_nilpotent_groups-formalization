module

public import QINilpotent.PaperII.SymbolLossWords.Simple

/-! The loss theorem for defining relations. Iteration terminates at a marked simple root of strictly higher degree whenever the original loss is not simple. -/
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
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

def Occurs (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (q : ℕ) (δ : T →ₗ[ℝ] ℝ) :=
  ∃ B : Chain L 2, Pure H μ q δ B ∧ Cycle e B ∧ B ∉ boundaries H 1 q

theorem Occurs.witness (h : Occurs H μ q δ) :
    ∃ B : Chain L 2, Pure H μ q δ B ∧ B ≠ 0 := by
  obtain ⟨B,h,_,v⟩ := h
  exact ⟨B,h,fun e => v (e.symm ▸ (boundaries H 1 q).zero_mem)⟩

theorem Occurs.bound (h : Occurs H μ q δ) : q ≤ 2*(c+1) := by
  obtain ⟨_,m,n⟩ := h.witness
  exact degree_bound H m.1 n

include g

theorem Peak.occurs (t : Peak R Y μ δ r) : Occurs H μ q δ := occurrence g t.wt t.active.ne

theorem Occurs.marked (d : Line Y μ) (o : Occurs H μ q δ)
    (a : δ ∈ nodes (fullGroup H.horizontal) Y) : 0 < μ (coroot δ) := by
  obtain ⟨B,h,v⟩ := o.witness
  apply (g.active_iff a.1).mp
  by_contra z
  exact v (show B ∈ (⊥ : Submodule ℝ _) from simple_span g d a h _ (fun m => (z m).elim))

variable [IsIsometricSMul G G] (line₀ : Line Y μ) (bad : ¬ globalAffinity D)
include line₀ bad

theorem short_relation (t : Peak R Y μ δ r) (high : NoHigher H Y μ 1 q δ) :
    δ ∈ nodes (fullGroup H.horizontal) Y ∧ 0 < μ (coroot δ) := by
  have a := relation g line₀ bad t high
  exact ⟨a,(t.occurs g).marked g line₀ a⟩

theorem terminal_steps (m : ℕ) (h : 2*(c+1) < q+m) (t : Peak R Y μ δ r) :
    ∃ j κ, q ≤ j ∧ δ-κ ∈ cone H Y ∧ κ ∈ nodes (fullGroup H.horizontal) Y ∧
      0 < μ (coroot κ) ∧ Occurs H μ j κ ∧ (q = j → δ = κ) := by
  induction m generalizing q M r δ with
  | zero => have := (t.occurs g).bound; omega
  | succ m ih =>
    by_cases v : NoHigher H Y μ 1 q δ
    · obtain ⟨a,b⟩ := short_relation g line₀ bad t v
      exact ⟨q,δ,le_rfl,by rw [sub_self]; exact zero_mem _,a,b,t.occurs g,fun _ => rfl⟩
    unfold NoHigher at v
    push Not at v
    obtain ⟨j,l,κ,u,B,b,c₀,w⟩ := v
    obtain ⟨M,ng,ip,fd,⟨Q⟩⟩ := cohomology g.polar 1 j
    have e := class_weight (R := Q) g b c₀
    have k := t.higher g line₀ l u e (mt (Q.kernel _).mp w)
    have s : InfStable Q ⊤ := fun _ _ _ _ => Submodule.mem_top
    obtain ⟨ν,a,z,_,p⟩ := ascent g s Submodule.mem_top e k
    obtain ⟨i,η,f,v,x,y,n,_⟩ := ih (q := j) (by omega) p
    have r := (cone H Y).add_mem ((cone H Y).add_mem u a) v
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at r
    exact ⟨i,η,by omega,r,x,y,n,by omega⟩

theorem terminal (t : Peak R Y μ δ r) :
    ∃ j κ, q ≤ j ∧ δ-κ ∈ cone H Y ∧ κ ∈ nodes (fullGroup H.horizontal) Y ∧
      0 < μ (coroot κ) ∧ Occurs H μ j κ ∧ (q = j → δ = κ) :=
  terminal_steps g line₀ bad (2*(c+1)+1) (by omega) t

theorem short_consequence (t : Peak R Y μ δ r) (n : δ ∉ nodes (fullGroup H.horizontal) Y) :
    ∃ j κ, q < j ∧ δ-κ ∈ cone H Y ∧ δ ≠ κ ∧ κ ∈ nodes (fullGroup H.horizontal) Y ∧
      0 < μ (coroot κ) ∧ Occurs H μ j κ := by
  obtain ⟨j,κ,b,k,m,u,p,f⟩ := terminal g line₀ bad t
  have e : δ ≠ κ := fun t => n (t.symm ▸ m)
  exact ⟨j,κ,b.lt_of_ne (mt f e),k,e,m,u,p⟩

end SymbolLoss

end QINilpotent.PaperII
