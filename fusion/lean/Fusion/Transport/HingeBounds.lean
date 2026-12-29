module

public import Fusion.Transport.HingeFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry CellTest

variable {S : Cell} {F : Flux S} {k θ Θ Ω K e β ω t d : ℝ}

theorem Island.Rapid.hinge_budget (p : Rapid S k θ Θ Ω K β d)
    (ht : F.turns k θ e β ω Ω) (t : ℝ) :
    2*S.a^2/d*localHeat F t d ≤ d*envelope S k t d := by
  have hd := p.width
  have ho := p.speed
  have hl := pow_le_pow_left₀ S.layer.le p.layer 2
  have hh : 0 ≤ localHeat F t d := integral_nonneg (density_pos t d)
  have he : 2*S.a^2/d ≤ d*(84*(K^2+Ω*d)/d^2) := by
    field_simp
    linarith only [hl,sq_nonneg K,mul_nonneg ho hd.le]
  exact (mul_le_mul_of_nonneg_right he hh).trans ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (p.localize ht t) hd.le))

theorem Island.Rapid.hinge_bound (p : Rapid S k θ Θ Ω K β d)
    (ht : F.turns k θ e β ω Ω) (t : ℝ) :
    F.hingeShift k t ≤ F.hingeCost k Ω + 2*d*envelope S k t d := by
  have hs := ht.2.2.2
  have hv := swirl_transverse p.valid ht.1 β ht.2.2.1
  have hd := p.width
  have hc := carried_smooth (hinge_smooth t d)
  obtain ⟨hi,he⟩ := hs _ hc
  have ho := F.output_compare (exact_continuous t) hc.continuous
    (fun x y _ _ => (hinge_gap hd t (x*y)).1)
  have hm := integral_mono hi ((F.weighted_integrable.const_mul (hingeRate S k Ω)).add
    ((density_integrable F t d).const_mul (2*S.a^2/d))) (fun z => (hinge_run p.valid hv hd t z).2)
  simp only [Pi.add_apply] at hm
  rw [integral_add (F.weighted_integrable.const_mul _) ((density_integrable F t d).const_mul _),
    integral_const_mul,integral_const_mul] at hm
  change _ ≤ F.hingeCost k Ω + 2*S.a^2/d*localHeat F t d at hm
  have hh := (hinge_input S k t hd).2
  change F.output (exactHinge t)-bentInput S k (fun x y => max (x*y-t) 0) ≤ _
  rw [he] at ho
  simp only [carried] at ho hm
  linarith only [ho,hh,hm,p.hinge_budget ht t]

theorem hinge_bounds : HingeTarget := by
  intro S F k θ Θ Ω K e β ω d ha ht hk hf hd hh hc t
  have p : Rapid S k θ Θ Ω K β d := ⟨ha,ht,(abs_nonneg _).trans hf.2.2.1,hk,hd,hh,hc⟩
  have hu := p.hinge_bound hf t
  have hl := hinge_floor S F k θ _ Ω ha hf.2.2.2 (swirl_transverse ha hf.1 β hf.2.2.1) t
  refine ⟨p.heat hf t,p.lift hf t,hl,hu,?_,?_,?_⟩
  · intro hm hm' q h hq hq' hp hw
    linarith only [hu,mul_le_mul_of_nonneg_left
      (fold_envelope ha.1 hm hm' hq hq' t hd hp hw) hd.le]
  · intro u hw hp hx
    refine hu.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (transverse_envelope ha.1 hw hp hx t hd) (by positivity : 0 ≤ 2*d)).trans_eq ?_))
    ring
  intro hm hm' hw hp hx
  refine hu.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (edge_envelope ha.1 hm hm' hw hp hx t hd) (by positivity : 0 ≤ 2*d)).trans_eq ?_))
  ring

end Fusion.Transport
