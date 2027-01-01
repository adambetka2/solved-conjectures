module

public import Fusion.Geometry.CameraSpace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory

variable {T : Rig} {c : Cell} {F G : Flux c} {q r s : Frame}
    {f g : Bank} {M H ε ρ σ x y : ℝ} {L : NNReal}

theorem mapped_load {X : Type} [MeasurableSpace X] (μ : FiniteMeasure X)
    {φ : X → ℝ} (hm : Measurable φ) : load (μ.map φ) = load μ := by
  rw [load,load,FiniteMeasure.toMeasure_map,Measure.real,Measure.real,
    Measure.map_apply hm MeasurableSet.univ]
  rfl

theorem label_map {R : ℝ} (a : ℝ) : Measurable (fun z : Segment R => a*z.val) :=
  measurable_const.mul measurable_subtypeVal

theorem ideal_unit (ht : F.total = 1) : unit (ideal F) := by
  rw [unit,ideal]
  simp only [mapped_load _ (label_map _)]
  rw [add_assoc _ (load F.high)]
  exact ht

theorem send_unit (hf : sensitive f L) (hq : unit q) : unit (send f q) := by
  obtain ⟨hl,hr,hu,hv⟩ := hf
  simpa only [unit,send,mapped_load _ hl.continuous.measurable,
    mapped_load _ hr.continuous.measurable,mapped_load _ hu.continuous.measurable,
    mapped_load _ hv.continuous.measurable] using hq

def chain (f g : Bank) : Bank :=
  ⟨f.plus ∘ g.plus,f.minus ∘ g.minus,f.high ∘ g.high,f.low ∘ g.low⟩

theorem chain_bound (hf : bounded f M) (hg : sensitive g L) : bounded (chain f g) M := by
  obtain ⟨hp,hm,hh,hl,hp',hm',hh',hl'⟩ := hf
  obtain ⟨hu,hv,ha,hb⟩ := hg
  exact ⟨hp.comp hu.continuous.measurable,hm.comp hv.continuous.measurable,
    hh.comp ha.continuous.measurable,hl.comp hb.continuous.measurable,
    fun _ => hp' _,fun _ => hm' _,fun _ => hh' _,fun _ => hl' _⟩

theorem chain_size {K : NNReal} (hf : sensitive f L) (hg : sensitive g K) :
    sensitive (chain f g) (L*K) :=
  ⟨hf.1.comp hg.1,hf.2.1.comp hg.2.1,hf.2.2.1.comp hg.2.2.1,hf.2.2.2.comp hg.2.2.2⟩

theorem send_tally (hf : bounded f M) (hg : sensitive g L) (q : Frame) :
    tally (send g q) f = tally q (chain f g) := by
  obtain ⟨hp,hm,hh,hl,_⟩ := hf
  obtain ⟨hu,hv,ha,hb⟩ := hg
  simp only [tally,send,FiniteMeasure.toMeasure_map,
    integral_map hu.continuous.aemeasurable hp.aestronglyMeasurable,
    integral_map hv.continuous.aemeasurable hm.aestronglyMeasurable,
    integral_map ha.continuous.aemeasurable hh.aestronglyMeasurable,
    integral_map hb.continuous.aemeasurable hl.aestronglyMeasurable,chain,Function.comp_apply]

theorem send_near (hH : 0 < H) (hg : sensitive g H.toNNReal) (hn : near q r ε ρ) :
    near (send g q) (send g r) ε (H*ρ) := by
  intro M L f hM hf hl
  have he : ρ = 0 ∨ sensitive (chain f g) (L*H.toNNReal) := by
    rcases hl with hd|hd
    · exact Or.inl ((mul_eq_zero.mp hd).resolve_left hH.ne')
    exact Or.inr (chain_size hd hg)
  have hi := hn M _ _ hM (chain_bound hf hg) he
  rw [send_tally hf hg,send_tally hf hg]
  simpa only [NNReal.coe_mul,Real.coe_toNNReal H hH.le,mul_assoc] using hi

end Fusion.Geometry.Imaging
