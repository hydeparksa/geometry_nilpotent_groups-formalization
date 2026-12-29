module

public import QINilpotent.PaperII.Weak.Mixed

/-! Paper II §2, red:module. Compute commutators directly by conjugation.
The derivative of the adjoint action raises the given filtration. This
avoids an independent hypothesis on the order of the field operators. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (T : Triangular e)

theorem exp_neg (e : ExpChart G L) (x : L) : e.exp (-x) = (e.exp x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa [e.zero] using (e.line x (-1) 1).symm

theorem ad_zero (v : L) : T.ad 0 v = v := by
  apply e.exp.injective
  rw [← T.conj,e.zero,one_mul,inv_one,mul_one]

theorem ad_formula (v w : L) : T.ad v w = e.product (e.product (v,w),-v) := by
  apply e.exp.injective
  simp only [← T.conj,ExpChart.product,e.exp.apply_symm_apply,exp_neg]

noncomputable def bracket (a b : L) := deriv (fun s : ℝ => T.ad (s • a) b) 0

theorem bracket_deriv (law : smoothLaw e) (a b : L) :
    HasDerivAt (fun s : ℝ => T.ad (s • a) b) (bracket T a b) 0 := by
  apply DifferentiableAt.hasDerivAt
  have line : ContDiff ℝ ∞ (fun s : ℝ => s • a) := contDiff_id.smul contDiff_const
  have cd := ContDiff.comp law
    ((ContDiff.comp law (line.prodMk (contDiff_const (c := b)))).prodMk line.neg)
  simp_rw [ad_formula T]
  exact cd.differentiable (by simp) _

theorem bracket_raises [FiniteDimensional ℝ L] (law : smoothLaw e)
    (a : L) {b : L} {k : ℕ} (hb : b ∈ T.stage k) : bracket T a b ∈ T.stage (k+1) := by
  apply (T.stage (k+1)).isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp (bracket_deriv T law a b))
  apply Eventually.of_forall
  intro t
  rw [zero_add,zero_smul,ad_zero]
  have h : t • a ∈ T.stage 0 := by rw [T.start]; exact Submodule.mem_top
  exact (T.stage _).smul_mem _ (T.raise h hb).2

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : G → Z}

theorem conjugated_field (law : smoothLaw e) (hf : smooth e f) (g : G) (a b : L) (s : ℝ) :
    deriv (fun t : ℝ => f (g * e.exp (t • b) * e.exp (s • (-a)))) 0 =
      field e (T.ad (s • a) b) f (g * e.exp (s • (-a))) := by
  have eq (t : ℝ) : g * e.exp (t • b) * e.exp (s • (-a)) =
      g * e.exp (s • (-a)) * e.exp (t • T.ad (s • a) b) := by
    rw [← map_smul,← T.conj,smul_neg,exp_neg]
    group
  simp_rw [eq]
  exact (field_zero law hf _ _).deriv

theorem field_commutator (law : smoothLaw e) (hf : smooth e f) (g : G) (a b : L) :
    field e a (field e b f) g - field e b (field e a f) g = field e (bracket T a b) f g := by
  let F := fun z : ℝ × ℝ => f (g * e.exp (z.1 • b) * e.exp (z.2 • (-a)))
  have cd : ContDiff ℝ ∞ F := by
    have d : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1 • b,z.2 • (-a))) := by fun_prop
    have h := (law.translate hf g).comp (ContDiff.comp law d)
    simpa only [F,ExpChart.product,Function.comp_def,e.exp.apply_symm_apply,mul_assoc] using h
  have eq := mixed cd
  unfold F at eq
  have inner (x : G) : deriv (fun s : ℝ => f (x * e.exp (s • (-a)))) 0 =
      -field e a f x := by rw [(field_zero law hf _ _).deriv,field,field,map_neg]
  simp_rw [inner,conjugated_field T law hf] at eq
  have lhs : deriv (fun s : ℝ => -field e a f (g * e.exp (s • b))) 0 =
      -field e b (field e a f) g := ((field_zero law (hf.field law a) g b).neg).deriv
  rw [lhs] at eq
  have h := (field_zero law (hf.gradient law) g (-a)).clm_apply (bracket_deriv T law a b)
  have rhs : deriv (fun s : ℝ => field e (T.ad (s • a) b) f (g * e.exp (s • (-a)))) 0 =
      field e (-a) (gradient e f) g b + field e (bracket T a b) f g := by
    simpa only [zero_smul,ad_zero,e.zero,mul_one] using! h.deriv
  rw [rhs] at eq
  have link : field e (-a) (gradient e f) g b = -field e a (field e b f) g := by
    have h₁ := (field_zero law (hf.gradient law) g (-a)).clm_apply
      (hasDerivAt_const (0 : ℝ) b)
    have h₂ := field_zero law (hf.field law b) g (-a)
    have e₁ := h₁.unique h₂
    simpa only [map_zero,add_zero,field,map_neg] using e₁
  rw [link] at eq
  rw [sub_eq_add_neg,eq,← add_assoc,add_neg_cancel,zero_add]

end QINilpotent.PaperII.Weak
