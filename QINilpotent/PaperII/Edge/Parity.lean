module

public import QINilpotent.PaperII.Edge.Endpoint
public import Mathlib.Analysis.Normed.Module.Connected

/-! A non-vanishing homogeneous map from the punctured
parameter space to a line must have even degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Edge
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem line_smul (m : X ∈ M) (n : X ≠ 0) (d : finrank ℝ M = 1) (k : Y ∈ M) :
    ∃ r : ℝ, r • X = Y := by
  have e := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem X M).mpr m)
    (show finrank ℝ M ≤ finrank ℝ (ℝ ∙ X) from by rw [finrank_span_singleton n,d])
  exact Submodule.mem_span_singleton.mp (e.symm ▸ k)

theorem line_nonzero (m : X ∈ M) (n : X ≠ 0) (d : finrank ℝ M = 1) (k : Y ∈ M)
    (l : Y ≠ 0) : frob X Y ≠ 0 := by
  obtain ⟨r,rfl⟩ := line_smul m n d k
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (fun e => l (by rw [e,zero_smul])) (frob_pos n).ne'

omit [FiniteDimensional ℝ V] in
theorem power_continuous (M : Submodule ℝ (V →L[ℝ] V)) (Y : V →L[ℝ] V) (n : ℕ) :
    Continuous (fun X : M => (br X.val ^ n) Y) := by
  induction n with
  | zero => simp; exact continuous_const
  | succ n ih =>
    simp_rw [step,br_eq]
    exact (continuous_subtypeVal.mul ih).sub (ih.mul continuous_subtypeVal)

theorem even_degree (m : finrank ℝ M = 1) (d : 2 ≤ finrank ℝ U)
    (h : ∀ X ∈ U, (br X ^ n) Y ∈ M) (k : ∀ X ∈ U, X ≠ 0 → (br X ^ n) Y ≠ 0) :
    Even n := by
  by_contra! o
  have ne : U ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨X,x,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let u : U := ⟨X,x⟩
  let f := fun A : U => frob ((br X ^ n) Y) ((br A.val ^ n) Y)
  have p : 0 < f u := frob_pos (k _ x nx)
  have l : f (-u) ≤ 0 := by
    change frob ((br X ^ n) Y) ((br (-X) ^ n) Y) ≤ 0
    rw [map_neg,o.neg_pow (br X : Module.End ℝ (V →L[ℝ] V)),LinearMap.neg_apply,map_neg,neg_nonpos]
    exact p.le
  have cf : Continuous f := (frob ((br X ^ n) Y)).continuous_of_finiteDimensional.comp (power_continuous U Y n)
  have b : u ≠ 0 := fun q => nx (congrArg Subtype.val q)
  have conn := isConnected_compl_singleton_of_one_lt_rank (one_lt_rank_of_one_lt_finrank d) (0 : U)
  obtain ⟨v,hv,t⟩ := conn.isPreconnected.intermediate_value
    (show -u ∈ ({0} : Set U)ᶜ from neg_ne_zero.mpr b) (show u ∈ ({0} : Set U)ᶜ from b)
    cf.continuousOn ⟨l,p.le⟩
  exact line_nonzero (h _ x) (k _ x nx) m (h _ v.property)
    (k _ v.property fun z => hv (Subtype.ext z)) t

end QINilpotent.PaperII.Edge
