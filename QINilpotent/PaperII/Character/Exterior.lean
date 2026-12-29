module

public import QINilpotent.PaperII.Character.Separation
public import QINilpotent.PaperII.Character.Count
public import QINilpotent.PaperII.Euler.Exterior

/-! On the exterior basis the weights add. A non-zero Euler coefficient
is therefore the alternating sum on a single eigenspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Homology Euler exteriorPower
variable {L ι : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Fintype ι] [LinearOrder ι]
    {A B : L →L[ℝ] L} {s t : ℝ} {w : ι → Parity.Degree}
    {b : Basis ι ℝ L} {n : ℕ} {p : Parity.Degree}

omit [LinearOrder ι] [Fintype ι] in
theorem power_sum (hs : s ≠ 0) (ht : t ≠ 0) (w : ι → Parity.Degree) (u : Finset ι) :
    power s t (∑ i ∈ u, w i) = ∏ i ∈ u, power s t (w i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [power]
  | insert j u hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,power_add hs ht,ih]

noncomputable def wedges (b : Basis ι ℝ L) (n : ℕ) :
    Basis (Set.powersetCard ι n) ℝ (Chain L n) :=
  (b.exteriorPower n).map (exteriorEquiv L n)

omit [Fintype ι] in
theorem wedge_eigen (h : ∀ i, A (b i) = power s t (w i) • b i)
    (hs : s ≠ 0) (ht : t ≠ 0) (u : Set.powersetCard ι n) :
    pushChain A n (wedges b n u) = power s t (weight w n u) • wedges b n u := by
  let f := (u.val.orderIsoOfFin u.property).toEquiv
  rw [wedges,Basis.map_apply,basis_apply,ιMulti_family,exterior_simple,push_simple,weight,
    power_sum hs ht,← Finset.prod_coe_sort,← Equiv.prod_comp f]
  apply ContinuousLinearMap.ext
  intro α
  change α (fun j => A (b (f j).val)) = (_ : ℝ) • α (fun j => b (f j).val)
  simp_rw [h]
  exact α.map_smul_univ (fun j => power s t (w (f j).val)) (fun j => b (f j).val)

noncomputable def space (A : L →L[ℝ] L) (p : Parity.Degree) (n : ℕ) :=
  End.eigenspace (M := Chain L n) (pushChain A n) (code p)

theorem euler (h : ∀ i, A (b i) = code (w i) • b i) (p : Parity.Degree) :
    coeff (degrees w) p.1 p.2 = ∑ n ∈ Finset.range (finrank ℝ L + 1),
      (-1:ℤ)^n * finrank ℝ (space A p n) := by
  rw [count,finrank_eq_card_basis b]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [space,eigen_rank (wedges b n) (μ := weight w n)
    (wedge_eigen (s:=2) (t:=3) h (by norm_num) (by norm_num))]

omit [Fintype ι] in
theorem simultaneous (h : ∀ i, A (b i) = code (w i) • b i)
    (h' : ∀ i, B (b i) = power s t (w i) • b i) (hs : s ≠ 0) (ht : t ≠ 0)
    {z : Chain L n} (hz : z ∈ space A p n) : pushChain B n z = power s t p • z := by
  apply (End.mem_eigenspace_iff (M := Chain L n) (f := pushChain B n) (μ := power s t p)).mp
  have g : ∀ u : Set.powersetCard ι n,
      pushChain A n (wedges b n u) = code (weight w n u) • wedges b n u :=
    wedge_eigen h (by norm_num) (by norm_num)
  refine eigen_le g (fun j e => End.mem_eigenspace_iff.mpr ?_) ⟨?_,hz⟩
  · rw [wedge_eigen h' hs ht,e]
  rw [(wedges b n).span_eq]
  exact Submodule.mem_top

end QINilpotent.PaperII.Character
