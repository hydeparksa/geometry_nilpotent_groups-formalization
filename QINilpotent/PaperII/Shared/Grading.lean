module

public import QINilpotent.PaperII.Shared.MotionLine

/-! Paper II §2, red:shift. A closed dilation-invariant subgroup
contains the leading homogeneous component of each of its exponential
lines. We extract it by letting the dilation parameter tend to zero. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

def inLie (e : ExpChart G L) (N : Subgroup G) (v : L) : Prop :=
  ∀ t : ℝ, e.exp (t • v) ∈ N

variable {N : Subgroup G} {v w : L} {T : Triangular e} {p : ℕ}

theorem inLie.smul (hv : inLie e N v) (s : ℝ) : inLie e N (s • v) := by
  intro t
  rw [smul_smul]
  exact hv _

theorem inLie.add (hv : inLie e N v) (hw : inLie e N w) (hc : IsClosed (N : Set G)) :
    inLie e N (v+w) := by
  intro t
  rw [smul_add]
  apply hc.mem_of_tendsto (e.trotter (t • v) (t • w))
  exact Eventually.of_forall fun n => N.pow_mem (N.mul_mem (hv.smul t _) (hw.smul t _)) n

theorem inLie.sub (hv : inLie e N v) (hw : inLie e N w) (hc : IsClosed (N : Set G)) :
    inLie e N (v-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hv.add (hw.smul (-1)) hc

theorem inLie.ad [N.Normal] (hv : inLie e N v) (T : Triangular e) (x : L) :
    inLie e N (T.ad x v) := by
  intro t
  rw [← map_smul,← T.conj]
  exact Subgroup.Normal.conj_mem _ (hv t) _

/-- The filtration starts at stage zero, whose leading vectors have
weight one. Every vector splits into a vector of that weight and a
vector in the next stage. -/
structure Grading (T : Triangular e) (D : Dilations G) where
  linear : ℝ → L →ₗ[ℝ] L
  action : ∀ r : ℝ, 0 < r → ∀ v, D.δ r (e.exp v) = e.exp (linear r v)
  nested : ∀ p, T.stage (p+1) ≤ T.stage p
  split : ∀ p, ∀ v ∈ T.stage p, ∃ a : L,
    (∀ r : ℝ, 0 < r → linear r a = (r^(p+1)) • a) ∧ v-a ∈ T.stage (p+1)

namespace Grading
variable (M : Grading T D)

def pure (p : ℕ) (v : L) : Prop :=
  ∀ r : ℝ, 0 < r → M.linear r v = (r^(p+1)) • v

theorem line (hv : M.pure p v) :
    Homogeneous D (p+1) (fun t : ℝ => e.exp (t • v)) := by
  refine ⟨e.exp.continuous.comp (continuous_id.smul continuous_const),e.line v,?_⟩
  intro r hr t
  rw [M.action r hr,map_smul,hv r hr,smul_smul,mul_comm]

theorem leading_limit (hp : p ≤ T.depth) (hv : v ∈ T.stage p) :
    ∃ a, M.pure p a ∧ v-a ∈ T.stage (p+1) ∧
      Tendsto (fun r : ℝ => (r^(p+1))⁻¹ • M.linear r v) (𝓝[>] 0) (𝓝 a) := by
  induction hp using Nat.decreasingInduction generalizing v with
  | self =>
    rw [T.stop] at hv
    have hz : v = 0 := hv
    subst v
    exact ⟨0,fun r _ => by simp,by simp,by simp⟩
  | of_succ p hp ih =>
    obtain ⟨a,ha,tail⟩ := M.split p v hv
    obtain ⟨d,_,_,hd⟩ := ih tail
    refine ⟨a,ha,tail,?_⟩
    have r0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h := (r0.smul hd).add_const a
    rw [zero_smul,zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : 0 < r := hr
    have eq : r * (r^(p+1+1))⁻¹ = (r^(p+1))⁻¹ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hpos.ne',one_mul]
    rw [smul_smul,eq,map_sub,ha r hpos,smul_sub,inv_smul_smul₀ (by positivity),sub_add_cancel]


theorem split_invariant (hp : p ≤ T.depth) (hv : v ∈ T.stage p) (hi : inLie e N v)
    (hc : IsClosed (N : Set G)) (hn : ∀ r : ℝ, 0 < r → ∀ x ∈ N, D.δ r x ∈ N) :
    ∃ a, M.pure p a ∧ a ∈ T.stage p ∧ inLie e N a ∧ v-a ∈ T.stage (p+1) ∧ inLie e N (v-a) := by
  obtain ⟨a,ha,tail,lim⟩ := M.leading_limit hp hv
  have inv : inLie e N a := by
    intro t
    apply hc.mem_of_tendsto ((e.exp.continuous.tendsto _).comp (lim.const_smul t))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : 0 < r := hr
    have m := hn r hpos _ (hi (t * (r^(p+1))⁻¹))
    rw [M.action r hpos,map_smul,← smul_smul] at m
    exact m
  have mem := (T.stage p).sub_mem hv (M.nested p tail)
  rw [sub_sub_cancel] at mem
  exact ⟨a,ha,mem,inv,tail,hi.sub inv hc⟩

end Grading

theorem Horizontal.scale_I [IsTopologicalGroup G] (P : Horizontal e D V)
    (E : Submodule ℝ V) (r : ℝ) (hr : 0 < r) : ∀ x ∈ P.I E, D.δ r x ∈ P.I E := by
  let S := (P.lines E).generators
  let N := P.I E
  have hN : N.Normal := (Subgroup.normalClosure S).is_normal_topologicalClosure
  have cl : IsClosed (N : Set G) := (Subgroup.normalClosure S).isClosed_topologicalClosure
  have core : S ⊆ (N.comap (D.δ r).toMonoidHom : Set G) :=
    fun _ hx => (Subgroup.normalClosure S).le_topologicalClosure
      (Subgroup.subset_normalClosure ((P.lines E).scale_mem hx hr))
  exact fun _ hx => (Subgroup.normalClosure S).topologicalClosure_minimal
    (Subgroup.normalClosure_le_normal core) (cl.preimage (D.continuous hr)) hx

end QINilpotent.PaperII
