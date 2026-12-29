module

public import QINilpotent.PaperI.EstimateFlux.Signed
public import QINilpotent.PaperII.Carnot.Horizontal

/-! Testing against the additive coordinates detects the mass of each
primitive in a divergence. Only the first layer occurs in these tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] (H : Stratified e δ i c)

/-- A scalar coordinate of the abelianisation. -/
noncomputable def generatorCoord (H : Stratified e δ i c) (l : Dual ℝ V) : L →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (l.comp H.first).toContinuousLinearMap

theorem generatorCoord_field (l : Dual ℝ V) (v : V) :
    leftDeriv e (i v) (generatorCoord H l) = fun _ => (l v : ℂ) := by
  funext x
  let p := generatorCoord H l
  have eq (t : ℝ) : p (e.product (x,t • i v)) = p x + t • (l v : ℂ) := by
    change (l (H.first _) : ℂ) = (l (H.first x) : ℂ) + _
    rw [H.first_product,map_add,map_smul,H.first_incl,map_smul,Complex.ofReal_add]
    exact congrArg (_ + ·) (map_smul Complex.ofRealCLM t (l v))
  have der := left_at H.smooth p.contDiff (i v) x
  rw [funext eq] at der
  exact der.unique (by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (l v : ℂ)).const_add (p x)))

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {φ : Kernel e}

def FirstZero (ν : Measure L) [IsAddHaarMeasure ν] (H : Stratified e δ i c)
    (φ : Kernel e) : Prop :=
  ∀ l : Dual ℝ V, density ν (generatorCoord H l).continuous φ = 0

theorem generatorCoord_integrate (l : Dual ℝ V) (v : V) (φ : Kernel e) :
    density ν (generatorCoord H l).continuous (testField (stratifiedLaw H) univ (i v) φ) =
      -(mass ν φ • (l v : ℂ)) := by
  let p := generatorCoord H l
  have a : Represents ν (density (e := e) (Ω := univ) ν p.continuous) p :=
    ⟨p.contDiff,fun _ => rfl⟩
  have b := a.left H (mem_first_stratum _ _ v)
  rw [generatorCoord_field] at b
  have eq := b.2 φ
  rw [weakField_apply,integral_smul_const] at eq
  simpa only [neg_neg] using! congrArg Neg.neg eq

theorem FirstZero.masses {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (h : FirstZero ν H φ) {f : ι → Kernel e}
    (eq : ∑ j, testField (stratifiedLaw H) univ (i (v j)) (f j) = φ) (j : ι) :
    mass ν (f j) = 0 := by
  classical
  have a := h (v.coord j)
  rw [← eq,_root_.map_sum] at a
  simp only [generatorCoord_integrate H,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
    apply_ite,Complex.ofReal_zero,Complex.ofReal_one,smul_zero,neg_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,neg_eq_zero,smul_eq_zero,one_ne_zero,or_false] at a
  exact a

theorem FirstZero.left {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (h : FirstZero ν H φ) (hm : mass ν φ = 0) :
    ∃ f : ι → Kernel e, (∀ j, mass ν (f j) = 0) ∧
      ∑ j, testField (stratifiedLaw H) univ (i (v j)) (f j) = φ := by
  obtain ⟨f,_,eq⟩ := split_word v _ (decompose H ν v isOpen_univ
    (connected_chart e) φ (cancel_one_iff.mpr hm))
  exact ⟨f,h.masses H v eq,eq⟩

theorem Cancels.first (h : Cancels ν 2 φ) : FirstZero ν H φ := by
  intro l
  apply h
  have a : Poly 2 (fun x => (l.comp H.first) x • (1 : ℂ)) := .mul _ (.const _ _)
  simpa only [Complex.real_smul,mul_one] using! a

end QINilpotent.PaperI.Estimates
