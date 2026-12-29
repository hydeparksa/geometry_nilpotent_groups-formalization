module

public import QINilpotent.PaperII.ShortSecant.Inverse

/-! Locally Lipschitz complex readings can be lifted along the same commuting plane. This gives simultaneous differentiation along all inverse secants at every good point. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Stratified Fibres Admissible Graph
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {s : Set G} {x : G} {v : V} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {b : G → A}
variable {ρ : ℕ → ℝ} {w : ℕ → G}

def Secants (H : Stratified e D i c) (F : G → G) (v : V) (m : G → ℂ) (x : G) : Prop :=
  ∀ (ρ : ℕ → ℝ) (w : ℕ → G), Tendsto ρ atTop (𝓝[>] 0) → Tendsto w atTop (𝓝 x) →
    (∀ n, F (w n) = F x * e.exp (ρ n • i v)) →
    Tendsto (fun n => (ρ n)⁻¹ • (m (w n) - m x)) atTop (𝓝 (relativeD H F m x v))

def Splits (T : ℂ →L[ℝ] V) := ∃ b : V →L[ℝ] ℂ, ∀ z, b (T z) = z

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem secants_lift (H : Stratified e D i c) (l : LocallyLipschitz F)
    (h : pansuAt D F x) (q : signed e D F x ≠ 0) (v : V) {U : G → G}
    (c : LocallyLipschitz U) (t : pansuAt D U x) (w : V →L[ℝ] ℂ) :
    Secants H F v (w ∘ H.horizontal.p ∘ U) x := by
  intro ρ y p d a
  obtain ⟨A,uA,tA⟩ := t
  let z := back H F x v
  have b := inverse_secant H l h q p d a
  have s := rescale_variable_local c p ((uA (e.exp (i z))).comp p) b
  have d₁ : H.pansuBlock U x z = H.horizontal.p (A (e.exp (i z))) := by
    change H.first (pansu e D U x (i z)) = H.first (e.exp.symm _)
    rw [uA.pansu_eq tA,e.logHom_apply]
  have d₂ : diff e i (w ∘ H.horizontal.p ∘ U) x = w.toLinearMap.comp (H.pansuBlock U x) := by
    apply diff_at
    exact fun r => w.hasFDerivAt.comp_hasDerivAt _ (H.block_deriv ⟨A,uA,tA⟩ r)
  rw [relativeD,d₂,LinearMap.comp_apply,show back H F x v = z from rfl,d₁]
  apply ((w.continuous.tendsto _).comp ((H.horizontal.cont.tendsto _).comp s)).congr'
  filter_upwards [p.eventually self_mem_nhdsWithin] with n hn
  simp only [Function.comp_apply,projected_rescale H.horizontal U x (show 0 < ρ n from hn),
    zoom_back,map_smul,map_sub]

theorem AreaMap.secants (h : AreaMap H μ F univ) (p : Flat e i T) (b : Splits T)
    (a : LocallyLipschitz m) (v : V) : ∀ᵐ x ∂μ, Secants H F v m x := by
  obtain ⟨w,d⟩ := b
  let U := Graph.sheet e i T 1 ∘ m
  have l : LocallyLipschitz U := (p.lip H 1).choose_spec.locallyLipschitz.comp a
  have t : w ∘ H.horizontal.p ∘ U = m := by
    funext x
    simp only [U,Graph.sheet,Function.comp_apply,one_mul,H.horizontal_exp,H.first_incl,d]
  filter_upwards [H.ae_pansu μ h.lip,h.regular,H.ae_pansu μ l] with x q k y
  exact t ▸ secants_lift H h.lip q (k (mem_univ _)) v l y w

end QINilpotent.PaperII.Short
