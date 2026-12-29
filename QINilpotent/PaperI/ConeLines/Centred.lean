module

public import QINilpotent.PaperI.ConeLines.Periods

/-! The first displacement of a map with identity differential is flat at the origin on every dilation ray. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] 
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {B : G → G}

structure Centred (D : Dilations G) (B : G → G) : Prop where
  lip : ∃ K, LipschitzWith K B
  one : B 1 = 1
  lim : limitAt D B 1 id

omit [IsTopologicalGroup G] in
theorem centred (gen : generates P) {K : ℝ≥0} (hf : LipschitzWith K B)
    (one : B 1 = 1) (h : blockAt P B 1 LinearMap.id) : Centred D B := by
  obtain ⟨A,m,_,l⟩ := h
  have a : ⇑A = id := funext (gen.unique (map_one A) (by
    intro v x
    rw [map_mul,l,LinearMap.id_apply]))
  exact ⟨⟨K,hf⟩,one,a ▸ m⟩

noncomputable def offset (P : Horizontal e D V) (B : G → G) (x : G) :=
  P.p (B x) - P.p x

omit [IsTopologicalGroup G] in
theorem Centred.flat [FiniteDimensional ℝ V] (b : Centred D B) (P : Horizontal e D V)
    (l : Dual ℝ V) : Flat D (fun x => l (offset P B x)) := by
  refine ⟨by simp [offset,b.one],fun x => ?_⟩
  have t := (P.cont.tendsto x).comp (b.lim x)
  have z := (l.continuous_of_finiteDimensional.tendsto _).comp (t.sub_const (P.p x))
  rw [sub_self,map_zero] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have p : 0 < r := hr
  have m := P.scale p (PaperII.rescale D B 1 r x)
  simp only [PaperII.rescale,b.one,inv_one,one_mul,MulEquiv.apply_symm_apply] at m
  change l (P.p (PaperII.rescale D B 1 r x) - P.p x) = _
  rw [← map_smul]
  apply congrArg l
  apply (smul_right_injective V p.ne')
  dsimp only
  rw [smul_sub,smul_inv_smul₀ p.ne',offset,P.scale p]
  simpa only [PaperII.rescale,b.one,inv_one,one_mul] using congrArg (· - r • P.p x) m.symm

omit [IsTopologicalGroup G] in
theorem Centred.offset_lip [IsIsometricSMul G G] [LocallyCompactSpace G]
    (b : Centred D B) (P : Horizontal e D V) :
    ∃ C, LipschitzWith C (offset P B) := by
  obtain ⟨_,m⟩ := P.proj_lip
  obtain ⟨_,h⟩ := b.lip
  exact ⟨_,(m.comp h).sub m⟩

end QINilpotent.PaperI.Cones
