module

public import QINilpotent.PaperII.Adapted.Collapse

/-! The norm functional has a minimum if each proper non-zero kernel
can be enlarged by a midpoint comparison. Only finite dimensionality
and irreducibility enter the compactness argument. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

def Comparison (F : (V →L[ℝ] V) → ℝ) (A : V →L[ℝ] V) :=
  ∀ a, Unimodular a → ∃ b, Unimodular b ∧ F b ≤ F a ∧
    ∀ x, ‖b x‖^2 ≤ ‖a x‖ * ‖a (A x)‖

theorem minimum {F : (V →L[ℝ] V) → ℝ} (hf : Continuous F)
    (h : ∀ U : Submodule ℝ V, U ≠ ⊥ → U ≠ ⊤ →
      ∃ A, Comparison F A ∧ ∃ x, x ∉ U ∧ A x ∈ U) :
    ∃ a, Unimodular a ∧ ∀ b, Unimodular b → F a ≤ F b := by
  by_cases z : Subsingleton V
  · exact ⟨1,one_unimodular,fun b _ => le_of_eq (congrArg F (Subsingleton.elim _ _))⟩
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp z
  by_contra bad
  choose g ug large least using fun n : ℕ => escaping hf bad (n + 1)
  let t (n : ℕ) := ‖g n‖⁻¹
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have lim : Tendsto t (u : Filter ℕ) (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (f := fun n : ℕ => (n : ℝ)) (g := fun n => ‖g n‖)
      (fun n => by linarith [large n]) tendsto_natCast_atTop_atTop)).mono_left (Ultrafilter.of_le _)
  have unit (n) : ‖t n • g n‖ = 1 := by
    have d : 0 < ‖g n‖ := lt_of_lt_of_le (by positivity) (large n)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),inv_mul_cancel₀ d.ne']
  let P (U : Submodule ℝ V) := ∃ (a : ℕ → V →L[ℝ] V) (X : V →L[ℝ] V),
    (∀ n, Unimodular (a n)) ∧ (∀ n, F (a n) ≤ F (g n)) ∧
    Tendsto (fun n => t n • a n) (u : Filter ℕ) (𝓝 X) ∧ LinearMap.ker X.toLinearMap = U
  have ex : ∃ U, P U := by
    obtain ⟨X,l⟩ := compact_limit u (a := fun n => t n • g n)
      (R := 1) (Eventually.of_forall fun n => (unit n).le)
    exact ⟨_,g,X,ug,fun _ => le_rfl,l,rfl⟩
  have : WellFoundedGT (Submodule ℝ V) := IsNoetherian.wf inferInstance
  obtain ⟨U,⟨a,X,ua,fa,hx,rfl⟩,maximal⟩ := exists_maximal_of_wellFoundedGT P ex
  have nX : 1 ≤ ‖X‖ := by
    apply ge_of_tendsto hx.norm
    filter_upwards with n
    rw [← unit n,norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (least n _ (ua n) (fa n)) (norm_nonneg _)
  have nt : LinearMap.ker X.toLinearMap ≠ ⊤ := by
    intro ht
    have zero : X = 0 := by
      ext x
      exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker X.toLinearMap by rw [ht]; trivial)
    norm_num [zero] at nX
  obtain ⟨A,comp,x,nx,mx⟩ := h _ (singular ua lim hx) nt
  choose b ub fb sq using fun n => comp (a n) (ua n)
  obtain ⟨Y,hy,q⟩ := midpoint_limit A hx sq
  have py : P (LinearMap.ker Y.toLinearMap) :=
    ⟨b,Y,ub,fun n => (fb n).trans (fa n),hy,rfl⟩
  have kill (v : V) (hv : X v = 0 ∨ X (A v) = 0) : v ∈ LinearMap.ker Y.toLinearMap := by
    have r := q v
    rcases hv with a|a <;> rw [a,norm_zero] at r
    all_goals
      apply LinearMap.mem_ker.mpr
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by simpa using r) (sq_nonneg _)))
  exact nx (maximal py (fun v hv => kill v (Or.inl hv)) (kill x (Or.inr mx)))

end QINilpotent.PaperII.Adapted
