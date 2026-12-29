module

public import QINilpotent.PaperII.AuditEuler.Weights

/-! A subspace invariant under a single dilation contains the individual homogeneous components of each vector. Subtracting the appropriate scalar multiple eliminates one weight at a time. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}
    (h : Positive B W A)

theorem isolate {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Submodule ℝ E}
    (T : Module.End ℝ E) (r : ℕ → ℝ) (inj : Function.Injective r)
    (stable : ∀ x ∈ S, T x ∈ S)
    (s : Finset ℕ) {j : ℕ} (a : j ∉ s) (x : E) (m : T x = r j • x)
    (u : ℕ → E) (b : ∀ i, T (u i) = r i • u i)
    (p : x + ∑ i ∈ s, u i ∈ S) : x ∈ S := by
  induction s using Finset.induction_on generalizing x u with
  | empty => simpa using p
  | @insert i s hi ih =>
    rw [Finset.mem_insert,not_or] at a
    let P := T - r i • LinearMap.id
    have d (k) (v) (l : T v = r k • v) : P v = (r k - r i) • v := by
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_smul,l]
    have w : P x + ∑ k ∈ s, P (u k) ∈ S := by
      have q : P (x + ∑ k ∈ insert i s, u k) ∈ S :=
        S.sub_mem (stable _ p) (S.smul_mem (r i) p)
      rw [Finset.sum_insert hi,map_add,map_add,d i _ (b i),sub_self,zero_smul,zero_add,_root_.map_sum] at q
      exact q
    have q := ih a.2 (P x) (by rw [d _ _ m,map_smul,m,smul_comm])
      (fun k => P (u k)) (fun k => by rw [d _ _ (b k),map_smul,b,smul_comm]) w
    rw [d _ _ m] at q
    exact (S.smul_mem_iff (sub_ne_zero.mpr (inj.ne a.1))).mp q

variable {S : Submodule ℝ (Chain L (n+1))}
    (stable : ∀ x ∈ S, pushChain (h.scale 2) _ x ∈ S)
include stable

theorem outside {U : Submodule ℝ (Chain L (n+1))} {x : Chain L (n+1)} (a : x ∈ S) (b : x ∉ U) :
    ∃ k, ∃ y ∈ h.piece n k, y ∈ S ∧ y ∉ U := by
  have t : x ∈ ⨆ k, h.piece n k := by rw [h.chain_total]; exact Submodule.mem_top
  obtain ⟨u,m,e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp t
  change ∑ k ∈ u.support, u k = x at e
  by_contra bad
  apply b
  rw [← e]
  apply Submodule.sum_mem
  intro j hj
  have l : u j ∈ S := isolate (E := Chain L (n+1)) (S := S)
    (pushChain (h.scale 2) _) (fun i => (2:ℝ)^(i+1))
    (fun _ _ q => Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective q))
    stable (u.support.erase j) (Finset.notMem_erase _ _) _
    (m j 2) u (fun k => m k 2) (by rw [Finset.add_sum_erase _ _ hj,e]; exact a)
  exact Classical.byContradiction fun k => bad ⟨j,u j,m j,l,k⟩

end QINilpotent.PaperII.Audit.Positive
