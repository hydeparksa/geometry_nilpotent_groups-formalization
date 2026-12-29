module

public import QINilpotent.PaperII.Adapted.Frame

/-! Relative closedness in the invertible operators. The full group
is cut out by the invariance of the relations between tensor words. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

def ClosedGroup (G : Subgroup (V ≃ₗ[ℝ] V)) : Prop :=
  ∀ A ∈ closure (operators G), A.det ≠ 0 → A ∈ operators G

theorem mem_operators : operator a ∈ operators G ↔ a ∈ G := by
  constructor
  · rintro ⟨b,hb,h⟩
    rwa [show a = b from LinearEquiv.ext (fun x => DFunLike.congr_fun h.symm x)]
  · exact fun h => ⟨a,h,rfl⟩

theorem one_mem (G : Subgroup (V ≃ₗ[ℝ] V)) : (1 : V →L[ℝ] V) ∈ operators G :=
  ⟨1,G.one_mem,rfl⟩

theorem powers_mem (h : A ∈ operators G) (n : ℕ) : A^n ∈ operators G := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem G
  | succ n ih => rw [pow_succ]; exact operators_mul ih h

theorem cancel_left (h : A ∈ operators G) (k : A * B ∈ operators G) : B ∈ operators G := by
  obtain ⟨a,ha,rfl⟩ := h
  have t := operators_mul (mem_operators.mpr (G.inv_mem ha)) k
  rwa [← mul_assoc,inv_op,one_mul] at t

omit [FiniteDimensional ℝ V] in
theorem flow_unit (X : V →L[ℝ] V) : flow X 0 = 1 := flow_zero X

theorem flow_pair (X : V →L[ℝ] V) (t : ℝ) : flow X t * flow X (-t) = 1 := by
  rw [← flow_add,add_neg_cancel,flow_unit]

theorem flow_det (X : V →L[ℝ] V) (t : ℝ) : (flow X t).det ≠ 0 := by
  obtain ⟨a,ha⟩ := flow_equiv X t
  rw [← ha]
  exact det_op a

theorem flow_neg_mem {t : ℝ} (h : flow X t ∈ operators G) : flow X (-t) ∈ operators G :=
  cancel_left h (by rw [flow_pair]; exact one_mem G)

theorem ClosedGroup.limit (hg : ClosedGroup G) {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → V →L[ℝ] V} (hf : Tendsto f l (𝓝 A))
    (h : ∀ᶠ i in l, f i ∈ operators G) (ha : A.det ≠ 0) : A ∈ operators G :=
  hg A (mem_closure_of_tendsto hf h) ha

section
variable {F L : Type*} [Group F] [MetricSpace F] [IsTopologicalGroup F]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart F L} {i : V →ₗ[ℝ] L} {D : Dilations F} {c : ℕ}
    [FiniteDimensional ℝ L]

theorem closed_full (H : Stratified e D i c) : ClosedGroup (fullGroup H.horizontal) := by
  obtain ⟨W,ng,ip,fd,ρ,q,h⟩ := words_exist e i c
  intro A hA ha
  obtain ⟨a,rfl⟩ := as_operator ha
  apply mem_operators.mpr
  apply (h.stabilises H a).mpr
  intro x hx
  have cl : IsClosed {B : V →L[ℝ] V | ρ.act B x ∈ LinearMap.ker q} :=
    (LinearMap.ker q).isClosed_of_finiteDimensional.preimage
      (ρ.cont.clm_apply continuous_const)
  apply closure_minimal _ cl hA
  rintro _ ⟨b,hb,rfl⟩
  exact (h.stabilises H b).mp hb x hx

end

end QINilpotent.PaperII.MatrixGroup
