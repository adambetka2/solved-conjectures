module

public import Gromov.CurvedNonlinear.Tools.TaylorLifting

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries
open scoped Classical

variable {ι R F A : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    [Field F] [CharZero F] {p : R →+* F} {D : ι → Derivation ℚ R R}
    {Q P G : Ideal R} {h c : R} {m k : ℕ} {w : (ι →₀ ℕ) →+ ℕ} {hd : Commutes D}
    [CommRing A]

structure clears (H t : A) (k : ℕ) : Prop where
  scalar : ∀ b, t*b = 0 → b = 0
  regular : ∀ b, H*b = 0 → b = 0
  bound : ∀ x (n : ℕ), H ∣ t^n*x → H ∣ t^k*x

lemma quotient_clears {J : Ideal A} {H t : A} (hb : boundedDivision J H t k) :
    clears (Ideal.Quotient.mk J H) (Ideal.Quotient.mk J t) k := by
  constructor
  · intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
    exact hb.scalar b
  · intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
    exact hb.regular b
  intro x n hh
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,hy⟩ := hh
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he := hy.symm
  rw [← map_pow,← map_mul,← map_mul,Ideal.Quotient.eq] at he
  obtain ⟨b,hb⟩ := hb.bound x y n he
  refine ⟨Ideal.Quotient.mk J b,Eq.symm ?_⟩
  rw [← map_pow,← map_mul,← map_mul,Ideal.Quotient.eq]
  exact hb

structure approaches (Q P G : Ideal R) (v : R →+* A) (t : A) : Prop where
  kernel : Q ≤ RingHom.ker v
  small : ∀ x ∈ P, t ∣ v x
  extra : ∃ x ∉ P, t ∣ v x
  outside : ∀ x, t ∣ v x → x ∈ G

lemma lifted_quotient {J : Ideal (MvPowerSeries ι R)} (hd : Commutes D)
    (hc : p c ≠ 0) (hh : RingHom.ker (undoWeight p w c) ≤ J) :
    ∃ v : R →+* MvPowerSeries ι R ⧸ J,
      ∀ x, v x = Ideal.Quotient.mk J (liftedSeries D w c x) := by
  let f := liftedSeries D w c
  let u := undoWeight p w c
  let e := Ideal.Quotient.mk J
  have he (x y) (hx : u x = u y) : e x = e y := by
    apply Ideal.Quotient.eq.mpr
    exact hh (by rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr hx)
  have ht (x) : u (f x) = Slice.taylor hd p x := lifted_series hd hc x
  refine ⟨{ toFun := fun x => e (f x)
            map_one' := by rw [← map_one e];apply he;rw [ht,map_one,map_one]
            map_zero' := by rw [← map_zero e];apply he;rw [ht,map_zero,map_zero]
            map_mul' := fun x y => by rw [← map_mul];apply he;rw [ht,map_mul,map_mul,ht,ht]
            map_add' := fun x y => by rw [← map_add];apply he;rw [ht,map_add,map_add,ht,ht] },
    fun _ => rfl⟩

omit [Fintype ι] [Algebra ℚ R] [CharZero F] in
lemma constant_undo (f : MvPowerSeries ι R) :
    constantCoeff (undoWeight p w c f) = p (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff,undo_coeff,map_zero,pow_zero,one_mul,coeff_zero_eq_constantCoeff]

lemma lift_difference (hd : Commutes D)
    (hh : ∀ a, a ≠ 0 → 0 < w a) (x : R) :
    ∃ B, liftedSeries D w c x - (C x + C c * B) ∈ RingHom.ker (undoWeight p w c) := by
  obtain ⟨B,hB⟩ := dilation_mod hh c (universalTaylor D x)
  refine ⟨B,?_⟩
  change dilation w c (universalTaylor D x) - _ ∈ _
  rw [hB,add_sub_add_right_eq_sub,RingHom.mem_ker,map_sub,undo_C,undo_C]
  have hx := congrArg (constantCoeff : MvPowerSeries ι F →+* F) (taylor_image hd p x)
  rw [Slice.taylor_const,constantCoeff_map] at hx
  rw [hx,sub_self]

theorem controlled_point (hd : Commutes D) (hf : Slice.Fractions p)
    (hl : RingHom.ker p < G)
    (hh : ∀ m : ℕ, Slice.taylor hd p h ^ m ∉ Q.map (Slice.taylor hd p)) :
    ∃ (B : Type) (_ : CommRing B) (v : R →+* B) (t : B) (k : ℕ),
      approaches Q (RingHom.ker p) G v t ∧ clears (v h) t k := by
  let T := Slice.taylor hd p
  let I := Q.map T
  obtain ⟨m,hm⟩ := regular_power I (T h)
  obtain ⟨c,w,k,hc,hc',hw,hu⟩ := uniform_division hd hf (Q ⊔ Ideal.span {h^(m+1)}) hl
  let u := undoWeight p w c
  let J := (powerKer I (T h) m).comap u
  let e := Ideal.Quotient.mk J
  have hj : RingHom.ker u ≤ J := by
    intro x hx
    change T h ^ m * u x ∈ I
    rw [RingHom.mem_ker.mp hx,mul_zero]
    exact I.zero_mem
  obtain ⟨v,hv⟩ := lifted_quotient hd hc' hj
  have hp (x : R) (hx : p x = 0) : e (C x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hj (by rw [RingHom.mem_ker,show u = _ from rfl,undo_C,hx,map_zero]))
  have hdiv (x : R) : e (C c) ∣ v x - e (C x) := by
    obtain ⟨B,hB⟩ := lift_difference (p := p) (c := c) hd hw x
    have he := Ideal.Quotient.eq.mpr (hj hB)
    rw [hv,he,map_add,map_mul,add_sub_cancel_left]
    exact dvd_mul_right _ _
  refine ⟨_,_,v,e (C c),k,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    rw [RingHom.mem_ker,hv,Ideal.Quotient.eq_zero_iff_mem]
    change T h^m * undoWeight p w c (liftedSeries D w c x) ∈ I
    rw [lifted_series hd hc']
    exact I.mul_mem_left _ (Ideal.mem_map_of_mem T hx)
  · intro x hx
    simpa [hp x hx] using hdiv x
  · refine ⟨c,hc',?_⟩
    simpa using dvd_add (hdiv c) (dvd_refl (e (C c)))
  · intro x hx
    have hx' : e (C c) ∣ e (C x) := by simpa using dvd_sub hx (hdiv x)
    obtain ⟨z,hz⟩ := hx'
    obtain ⟨B,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul] at hz
    have hz' : T h ^ m * u (C x - C c * B) ∈ I := Ideal.Quotient.eq.mp hz
    have he : constantCoeff (u (C x - C c * B)) = 0 := by
      by_contra hn
      rw [mul_comm] at hz'
      exact hh m (multiply_inverse I _ (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)) _ hz')
    rw [show u = _ from rfl,constant_undo,map_sub,map_mul,constantCoeff_C,constantCoeff_C] at he
    exact (G.sub_mem_iff_left (G.mul_mem_right (constantCoeff B) hc)).mp
      (hl.le (show x - c * constantCoeff B ∈ RingHom.ker p from he))
  · rw [hv]
    exact quotient_clears (weighted_bound hc' hu hm)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
