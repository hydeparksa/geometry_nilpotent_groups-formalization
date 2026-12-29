module

public import QINilpotent.PaperII.Strings.Endpoints

/-! Compute a conjugation flow by differentiating in the
moving frame. On the coroot plane its speed is twice the parameter. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

theorem moving {f : ℝ → V →L[ℝ] V} (init : f 0 = A)
    (d : ∀ t, HasDerivAt f (br X (f t)) t) (t : ℝ) : turn X A t = f t := by
  let g (s : ℝ) := flow X (-s) * f s * flow X s
  have der (s : ℝ) : HasDerivAt g 0 s := by
    have e := ((flow_reverse X s).mul (d s)).mul (flow_deriv X s)
    change HasDerivAt g ((-(flow X (-s)*X) * f s + flow X (-s) * br X (f s)) * flow X s +
      flow X (-s) * f s * (X * flow X s)) s at e
    simpa only [br_eq,mul_sub,sub_mul,add_mul,mul_assoc,neg_mul,neg_add_eq_sub,
      sub_right_comm,sub_self,zero_sub,neg_add_cancel] using e
  have eq := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) 0 t
  simp only [g,neg_zero,flow_unit,one_mul,mul_one,init] at eq
  rw [turn,eq,← mul_assoc,← mul_assoc,flow_pair,one_mul,mul_assoc,flow_pair,mul_one]

theorem fixed (h : br X A = 0) (t : ℝ) : turn X A t = A :=
  moving (f := fun _ => A) rfl (fun s => by rw [h]; exact hasDerivAt_const _ _) t

theorem half_turn (a : br X A = (2 : ℝ) • B) (b : br X B = -(2 : ℝ) • A) :
    turn X A (Real.pi/2) = -A := by
  let f (t : ℝ) := Real.cos (2*t) • A + Real.sin (2*t) • B
  have init : f 0 = A := by simp [f]
  have der (s : ℝ) : HasDerivAt f (br X (f s)) s := by
    have h : HasDerivAt (fun t : ℝ => 2*t) 2 s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul 2
    have d := (h.cos.smul_const A).add (h.sin.smul_const B)
    unfold f
    rw [map_add,map_smul,map_smul,a,b,smul_smul,smul_smul,mul_neg,← neg_mul,add_comm]
    exact d
  rw [moving init der]
  simp [f,two_mul]

end QINilpotent.PaperII.Strings
