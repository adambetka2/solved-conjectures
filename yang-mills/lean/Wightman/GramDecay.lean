import ShiftEdge
import PhysicalDecayCheck
import MassGap.QuantumRigidity.CompactTrace

set_option autoImplicit false
set_option maxHeartbeats 1000000
open YangMills YangMills.Wilson Filter MeasureTheory Real
open YMMassGap.Torus YMMassGap.Shift.OpenAI YMMassGap.Shift.OpenAI.TubeWave

namespace YMMassGap.GramTrace

variable {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g}

def Window (C : WilsonFamily g) (L : ℕ) : Prop :=
  ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ t : ℕ, 11 ≤ t ∧ 192*t ≤ L*den C N ∧
    box (action g (C.beta N p)) C.haar t (1/10)

theorem window_iff (C : WilsonFamily g) (L : ℕ) :
    Window C L ↔
      ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ t : ℕ, 11 ≤ t ∧ 192*t ≤ L*den C N ∧
        let Z := table (action g (C.beta N p)) C.haar
        2*Z (4*t) (4*t) (4*t) t - Z (4*t) (4*t) (4*t) (2*t) < 1/10 := by
  constructor
  · intro test
    refine test.mono fun p hp => hp.mono ?_
    rintro N ⟨t,ht,hs,h⟩
    exact ⟨t,ht,hs,(box_strict_iff _ _ (by omega : 0 < t) _).mpr h⟩
  · intro test
    refine test.mono fun p hp => hp.mono ?_
    rintro N ⟨t,ht,hs,h⟩
    exact ⟨t,ht,hs,(box_strict_iff _ _ (by omega : 0 < t) _).mp h⟩

theorem physical_decay (r : run.Realizes B) {L : ℕ} (hl : 0 < L)
    (test : Window run.family L) :
    let m := log (1900/96)/(2*(L:ℝ))
    0 < m ∧ ∃ (p : ℕ → ℕ) (h : StrictMono p),
      let T := (run.refine p h).hierarchy
      T.theory.Axioms ∧ Edge T m ∧ PhysicalDecayAt T m := by
  let C := run.family
  let m := log (1900/96)/(2*(L:ℝ))
  have hm : 0 < m := div_pos (log_pos (by norm_num)) (by positivity)
  have he : EvenPeriods C := fun p => dvd_trans (by decide : 2 ∣ 4) (r.1.periodFour p)
  let b := model C he id
  have pass : Shift.Pass b.R (b.cost C.haar) m := by
    refine box_pass hl (den C) b ?_
    refine (test.and_eventually (C.periodStrict.tendsto_atTop.eventually
      (eventually_ge_atTop (6*L)))).mono ?_
    rintro p ⟨hp,hp'⟩
    refine hp.mono ?_
    rintro N ⟨t,ht,hsize,cert⟩
    have e : 2*b.t p N = (C.period p).val * den C N := twice C he p N
    have h := Nat.mul_le_mul_right (den C N) hp'
    rw [Nat.mul_assoc] at h
    refine ⟨t,ht,hsize,by omega,?_,cert⟩
    change 2*(b.t p N:ℝ) = ((C.period p).val:ℝ)*den C N
    exact_mod_cast e
  rw [show b.cost C.haar = relative C from funext fun p => funext (cost_eq C he id p)] at pass
  obtain ⟨p,h,ax,edge⟩ := seam_edge r hm pass
  exact ⟨hm,p,h,ax,edge,(physicalDecayAt_iff_edge r p h hm).mpr edge⟩

theorem all_groups (input : ∀ g : GaugeGroup, g.IsSimple →
    ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧
      ∃ L : ℕ, 0 < L ∧ Window run.family L) : PositivePhysicalDecay := by
  intro g hg
  obtain ⟨B,run,r,L,hl,test⟩ := input g hg
  obtain ⟨hm,p,h,_,_,decay⟩ := physical_decay r hl test
  exact ⟨B,run,r,p,h,_,hm,decay⟩

end YMMassGap.GramTrace

#print axioms YMMassGap.GramTrace.window_iff
#print axioms YMMassGap.GramTrace.physical_decay
#print axioms YMMassGap.GramTrace.all_groups
