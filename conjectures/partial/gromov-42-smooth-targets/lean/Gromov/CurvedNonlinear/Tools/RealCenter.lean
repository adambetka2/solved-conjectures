module

public import Gromov.CurvedNonlinear.Tools.AccessibleCenter
public import Gromov.CurvedNonlinear.Tools.ApproachValue
public import Gromov.CurvedNonlinear.Tools.RealValue

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped Classical NNReal

variable {K L R : Type} [Field K] {V : ValuationSubring K} {s : V}
    [NormedField L] [IsUltrametricDist L] [CommRing R] {Q P G : Ideal R} {h : R}

lemma calibrate (hs : s ≠ 0) (ht : s ∈ maximalIdeal V) :
    ∃ (L : Type) (_ : NormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (u : V →+* L), (∀ x, ‖u x‖ ≤ 1) ∧ 0 < ‖u s‖ ∧ ‖u s‖ < 1 ∧
        ∀ x, IsUnit x → ‖u x‖ = 1 := by
  let v : Valuation V V.ValueGroup := Valuation.comap V.toSubring.subtype V.valuation
  have hp (x : V) : v x ≤ 1 := (V.valuation_le_one_iff _).mpr x.property
  have hpos : 0 < v s := V.valuation.pos_iff.mpr (fun h => hs (Subtype.ext h))
  have hl : v s < 1 := (V.valuation_lt_one_iff s).mp ht
  obtain ⟨L,hL,hU,hC,u,hu⟩ := valuation_field (realValue v hp hpos hl)
  have he (x : V) : ‖u x‖ = (cutNorm (v s) (v x) : ℝ) := hu x
  obtain ⟨ha,hb⟩ := cutNorm_small hpos hl
  refine ⟨L,hL,hU,hC,u,?_,by rw [he]; exact NNReal.coe_pos.mpr ha,
    by rw [he];exact NNReal.coe_lt_coe.mpr hb,?_⟩
  · intro x
    rw [he]
    exact NNReal.coe_le_coe.mpr
      ((cutNorm_mono hpos hl le_rfl (hp x)).trans_eq (cutNorm_one hpos hl))
  intro x hx
  rw [he,show v x = 1 from (V.valuation_eq_one_iff x).mp hx,cutNorm_one hpos hl,NNReal.coe_one]

lemma lift_root [IsAlgClosed K] (x : V) (m : ℕ) :
    ∃ y : V, y ^ (m+1) = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (Nat.succ_pos m)
  have ht : z ∈ V := by
    apply (V.valuation_le_one_iff _).mp
    by_contra! hh
    have hu : 1 < V.valuation z ^ (m+1) := one_lt_pow₀ hh (Nat.succ_ne_zero m)
    rw [← map_pow,hz] at hu
    exact hu.not_ge ((V.valuation_le_one_iff _).mpr x.property)
  refine ⟨⟨z,ht⟩,Subtype.ext ?_⟩
  exact hz

lemma root_radius [IsAlgClosed K] {u : V →+* L} (hs : 0 < ‖u s‖) (ht : ‖u s‖ < 1)
    (S : Finset V) (hS : ∀ a ∈ S, ‖u a‖ < 1) (m : ℕ) :
    ∃ c : disc L, c ≠ 0 ∧ ‖c‖ < 1 ∧ ∀ a ∈ S, ‖u a‖ ≤ ‖c‖^m := by
  obtain ⟨x,hx,hx'⟩ := Finset.exists_max_image (insert s S) (fun b => ‖u b‖)
    (Finset.insert_nonempty _ _)
  have hp := hs.trans_le (hx' s (Finset.mem_insert_self _ _))
  have hl : ‖u x‖ < 1 := (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ ht) (hS _)
  obtain ⟨y,hy⟩ := lift_root x m
  have he : ‖u y‖^(m+1) = ‖u x‖ := by rw [← norm_pow,← map_pow,hy]
  have hu : ‖u y‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero m)).mp
    (he.trans_lt hl)
  refine ⟨⟨u y,disc_mem.mpr hu.le⟩,?_,hu,fun a ha => (hx' a (Finset.mem_insert_of_mem ha)).trans ?_⟩
  · intro hh
    have hz : u y = 0 := congrArg Subtype.val hh
    rw [← he,hz,norm_zero,zero_pow (by omega)] at hp
    exact lt_irrefl _ hp
  rw [← he]
  exact pow_le_pow_of_le_one (norm_nonneg _) hu.le (Nat.le_succ m)

theorem advance_center {A : Type} [CommRing A] {v : R →+* A} {t : A} {k : ℕ}
    (hG : G.IsPrime) (ha : approaches Q P G v t) (hb : clears (v h) t k) :
    ∃ Z : Ideal R, Z.IsPrime ∧ P < Z ∧ Z ≤ G ∧ accessible Q Z h := by
  obtain ⟨K,hK,hA,V,a,s,ha,hs,hm,hk,hu⟩ := approach_value hG ha hb
  obtain ⟨L,hL,hU,hC,u,hb,hp,ht,he⟩ := calibrate hs hm
  let r := u.codRestrict (disc L).toSubring (fun x => disc_mem.mpr (hb x))
  let Z := RingHom.ker ((residue (disc L)).comp (r.comp a))
  have hz (x : R) : x ∈ Z ↔ ‖u (a x)‖ < 1 := disc_small (r (a x))
  have hdiv (x : R) (hx : s ∣ a x) : x ∈ Z := by
    obtain ⟨b,hb'⟩ := hx
    rw [hz,hb',map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb b)).trans_lt ht
  obtain ⟨x,hx,hx'⟩ := ha.extra
  have hh : u (a h) ≠ 0 := by
    intro he
    obtain ⟨b,hb⟩ := hk
    have hg := congrArg u hb
    rw [map_pow,map_mul,he,zero_mul] at hg
    exact pow_ne_zero k (norm_pos_iff.mp hp) hg
  refine ⟨Z,RingHom.ker_isPrime _,⟨fun x hx => hdiv x (ha.small x hx),fun hl => hx (hl (hdiv x hx'))⟩,
    ?_,?_⟩
  · intro y hy
    by_contra hn
    exact ((hz _).mp hy).ne (he _ (hu _ hn))
  intro S hS m
  have hl (b) (h : b ∈ S.image a) : ‖u b‖ < 1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact (hz _).mp (hS _ hy)
  obtain ⟨c,hc,hc',hc''⟩ := root_radius hp ht _ hl m
  refine ⟨L,hL,hU,hC,u.comp a,c,?_,hh,fun x => disc_mem.mpr (hb _),?_,hc,hc',
    fun x hx => hc'' _ (Finset.mem_image_of_mem a hx)⟩
  · intro y hy
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (ha.kernel hy),map_zero]
  intro y hy
  exact le_antisymm (hb _) (le_of_not_gt (mt (hz y).mpr hy))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
