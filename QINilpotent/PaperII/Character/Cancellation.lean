module

public import QINilpotent.PaperII.Character.Exterior
public import QINilpotent.PaperII.Euler.Lie

/-! If a non-zero weight supported no homology, the dimensions of its
boundary spaces would cancel in pairs, from degree zero to the top. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Homology Euler Variation
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {p : Parity.Degree} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {b : Basis ι ℝ L} {w : ι → Parity.Degree}

omit [FiniteDimensional ℝ L] in
theorem space_zero (A : L →L[ℝ] L) (hp : p ≠ 0) : space A p 0 = ⊥ := by
  apply bot_unique
  intro x hx
  have t : pushChain A 0 x = x := by
    refine ContinuousLinearMap.ext fun α => ?_
    rw [Homology.push_apply]
    congr 1
    exact ContinuousAlternatingMap.ext fun v => congrArg α (Subsingleton.elim _ _)
  have he : pushChain A 0 x = code p • x :=
    (End.mem_eigenspace_iff (M := Chain L 0)).mp hx
  apply (Submodule.mem_bot ℝ).mpr
  by_contra hn
  apply hp
  apply code_injective
  apply smul_left_injective ℝ hn
  change code p • x = code (0:Parity.Degree) • x
  rw [← he,t,show code (0:Parity.Degree) = 1 by simp [Bigrading.code,power],one_smul]

noncomputable def imageRank (H : Stratified e D i c) (A : L →L[ℝ] L)
    (p : Parity.Degree) (n : ℕ) :=
  finrank ℝ (LinearMap.range (boundaryMap H n) ⊓ space A p n : Submodule ℝ (Chain L n))

theorem image_top (H : Stratified e D i c) (A : L →L[ℝ] L) (p : Parity.Degree) :
    imageRank H A p (finrank ℝ L) = 0 := by
  let m := finrank ℝ L
  have hs : Subsingleton (Chain L (m+1)) :=
    (Module.finrank_zero_iff (R:=ℝ)).mp (by
      rw [chain_finrank,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)])
  have hz : boundaryMap H m = 0 := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply]
  unfold imageRank
  rw [LinearMap.range_eq_bot.mpr hz,bot_inf_eq]
  simp

def ExactAt (H : Stratified e D i c) (A : L →L[ℝ] L) (p : Parity.Degree) : Prop :=
  ∀ n, ∀ z ∈ space A p (n+1), Cycle e z → z ∈ LinearMap.range (boundaryMap H (n+1))

omit [Fintype ι] in
theorem ExactAt.rank (k : ExactAt H A p) (m : Realises H a A)
    (h : ∀ i, A (b i) = code (w i) • b i) (n : ℕ) :
    finrank ℝ (space A p (n+1)) = imageRank H A p n + imageRank H A p (n+1) := by
  have nat (z) : boundaryMap H n (pushChain A (n+1) z) = pushChain A n (boundaryMap H n z) := by
    apply ContinuousLinearMap.ext
    intro α
    rw [boundary_apply,Homology.push_apply,Homology.push_apply,boundary_apply,ce_pull H (bracket m)]
  have g : ∀ u : Set.powersetCard ι (n+1),
      pushChain A (n+1) (wedges b (n+1) u) = code (weight w (n+1) u) • wedges b (n+1) u :=
    wedge_eigen h (by norm_num) (by norm_num)
  have u := eigen_map (E := Chain L (n+1)) (F := Chain L n) (ι := Set.powersetCard ι (n+1))
    (A := pushChain A (n+1)) (B := pushChain A n) (wedges b (n+1)) (μ := weight w (n+1))
    g (boundaryMap H n) nat p
  have v : space A p (n+1) ⊓ LinearMap.ker (boundaryMap H n) =
      LinearMap.range (boundaryMap H (n+1)) ⊓ space A p (n+1) := by
    apply le_antisymm
    · rintro z ⟨hz,t⟩
      exact ⟨k n z hz ((cycle_iff H).mpr t),hz⟩
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    exact ⟨hz,(cycle_iff H).mp (boundary_cycle H z)⟩
  have r := rank_restriction (space A p (n+1)) (boundaryMap H n)
  rw [v] at r
  unfold space at r
  rw [u] at r
  exact r.symm


omit [Fintype ι] in
theorem ExactAt.partial_sum (k : ExactAt H A p) (m : Realises H a A)
    (h : ∀ i, A (b i) = code (w i) • b i) (hp : p ≠ 0) (l : ℕ) :
    ∑ n ∈ Finset.range (l+1), (-1:ℤ)^n * finrank ℝ (space A p n) =
      (-1:ℤ)^l * imageRank H A p l := by
  induction l with
  | zero =>
    simp [imageRank]
    rw [space_zero A hp,inf_bot_eq]
  | succ l ih =>
    rw [Finset.sum_range_succ,ih,k.rank m h l]
    push_cast
    rw [pow_succ]
    ring

theorem cycle_exists (m : Realises H a A) (h : ∀ i, A (b i) = code (w i) • b i)
    (hp : p ≠ 0) (nz : coeff (degrees w) p.1 p.2 ≠ 0) :
    ∃ (n : ℕ), ∃ z ∈ space A p (n+1), Cycle e z ∧ z ∉ LinearMap.range (boundaryMap H (n+1)) := by
  by_contra! bad
  have k : ExactAt H A p := bad
  apply nz
  rw [euler h,k.partial_sum m h hp,image_top,Nat.cast_zero,mul_zero]

end QINilpotent.PaperII.Character
