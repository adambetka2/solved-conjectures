module

public import Gromov.CurvedNonlinear.Tools.DiscEvaluation
public import Gromov.CurvedNonlinear.Tools.SpecialDisc

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {κ : Type} {c : disc K} {y : κ → discSeries ι K}
variable {I : Ideal (discSeries ι K)}
variable {S : discSeries κ K →+* discSeries ι K}
    {J : Type} [Fintype J] {z : J → discSeries ι K}

lemma choose_scale {B : Type} [Finite B] (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (u : B → disc K) (hu : ∀ i, ‖u i‖ < 1) :
    ∃ d : disc K, d ≠ 0 ∧ ‖d‖ < 1 ∧ ∀ i, d ∣ u i := by
  let t := insert c (Set.range u).toFinite.toFinset
  have hh : c ∈ t := Finset.mem_insert_self _ _
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image t (fun x => ‖x‖) ⟨c,hh⟩
  refine ⟨d,norm_pos_iff.mp ((norm_pos_iff.mpr hc).trans_le (hm _ hh)),?_,
    fun i => disc_dvd (hm _ (by simp [t]))⟩
  simp only [t,Finset.mem_insert,Set.Finite.mem_toFinset,Set.mem_range] at hd
  rcases hd with rfl|⟨i,rfl⟩
  · exact hs
  exact hu i

def nearSpan {A B : Type} [CommRing A] [CommRing B] (s : A →+* B)
    (v : J → B) (U : Ideal B) (x : B) :=
  ∃ d : J → A, x - ∑ j, s (d j) * v j ∈ U

section Span

variable {A B : Type} [CommRing A] [CommRing B]
    {s : A →+* B} {v : J → B} {U : Ideal B} {x x' t : B}

lemma nearSpan.mem (h : x ∈ U) : nearSpan s v U x :=
  ⟨fun _ => 0,by simpa only [map_zero,zero_mul,Finset.sum_const_zero,sub_zero] using h⟩

lemma nearSpan.add (h : nearSpan s v U x) (h' : nearSpan s v U x') :
    nearSpan s v U (x+x') := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := h'
  refine ⟨d+e,?_⟩
  simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,add_sub_add_comm]
  exact U.add_mem hd he

lemma nearSpan.sum {α : Type} (f : α → B) (L : Finset α)
    (h : ∀ i, nearSpan s v U (f i)) : nearSpan s v U (∑ i ∈ L, f i) := by
  induction L using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact nearSpan.mem U.zero_mem
  | insert i L hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma nearSpan.scale (h : nearSpan s v U x) (a : A) :
    nearSpan s v U (s a * x) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨fun j => a*d j,?_⟩
  simpa only [map_mul,mul_sub,Finset.mul_sum,mul_assoc] using U.mul_mem_left (s a) hd

lemma nearSpan.product (h : nearSpan s v U x)
    (ht : ∀ i, nearSpan s v U (t * v i)) : nearSpan s v U (t*x) := by
  obtain ⟨d,hd⟩ := h
  have hh := nearSpan.sum _ Finset.univ fun i => (ht i).scale (d i)
  have he := (nearSpan.mem (s := s) (v := v) (U.mul_mem_left t hd)).add hh
  simpa only [mul_sub,Finset.mul_sum,mul_left_comm t,sub_add_cancel] using he

end Span

lemma nearSpan.all (hc : c ≠ 0) (hS : substitution y S)
    (hu : constDisc ι c ∈ I) (h : nearSpan S z I 1)
    (ht : ∀ i j, nearSpan S z I (axis K i * z j)) (f : discSeries ι K) :
    nearSpan S z I f := by
  obtain ⟨P,Q,hQ⟩ := poly_approx f hc
  have hh : nearSpan S z I (discPoly P) := by
    clear hQ
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [discPoly_C,← hS.const,← mul_one (S _)]
      exact h.scale _
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | mul_X a i ha => rw [map_mul,discPoly_X,mul_comm]; exact ha.product (ht i)
  rw [sub_eq_iff_eq_add.mp hQ]
  exact (nearSpan.mem (I.mul_mem_right _ hu)).add hh

def errorSet (z : J → discSeries ι K) : Option (ι × J) → discSeries ι K
  | none => 1
  | some (i,j) => axis K i * z j

lemma finite_approximations [Fintype ι] (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (hS : substitution y S) (hz : generatesResidues I y z) :
    ∃ (a : disc K) (w : Option (ι × J) → discSeries ι K), ‖a‖ < 1 ∧
      (∀ j, w j ∈ I) ∧ ∀ f : discSeries ι K,
        ∃ (b : J → discSeries κ K) (d : Option (ι × J) → discSeries ι K)
          (g : discSeries ι K), f = (∑ j, S (b j) * z j) + (∑ j, d j * w j) + constDisc ι a * g := by
  have hr (f : discSeries ι K) : ∃ (b : J → discSeries κ K) (r : discSeries ι K)
      (u : disc K) (g : discSeries ι K), r ∈ I ∧ ‖u‖ < 1 ∧
      f - ∑ j, S (b j) * z j = r + constDisc ι u * g := by
    obtain ⟨p,hp⟩ := hz f
    rw [discProjection,Ideal.Quotient.eq] at hp
    obtain ⟨r,hr,v,⟨u,hu,g,rfl⟩,he⟩ := Submodule.mem_sup.mp hp
    exact ⟨fun j => discPoly (p j),r,u,g,hr,hu,by simp only [hS _];exact he.symm⟩
  choose b w u g hw hu he using fun i => hr (errorSet z i)
  obtain ⟨a,ha,ha',hd⟩ := choose_scale hc hs u hu
  let U := Ideal.span (Set.range w) ⊔ Ideal.span {constDisc ι a}
  have hh (i) : nearSpan S z U (errorSet z i) := by
    refine ⟨b i,?_⟩
    rw [he]
    exact Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self i)))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr
        (dvd_mul_of_dvd_left (map_dvd _ (hd i)) _)))
  refine ⟨a,w,ha',hw,fun f => ?_⟩
  have hU : constDisc ι a ∈ U := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨b',hb⟩ := nearSpan.all ha hS hU (hh none) (fun i j => hh (some (i,j))) f
  obtain ⟨r,hr,v,hv,he'⟩ := Submodule.mem_sup.mp hb
  obtain ⟨d,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
  obtain ⟨g',rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine ⟨b',d,g',?_⟩
  linear_combination -he'

lemma sum_rec {B : Type} [Fintype B] [CompleteSpace K] (hS : substitution y S)
    (hs : ‖c‖ < 1) (b : ℕ → B → discSeries κ K) (z : B → discSeries ι K) :
    ∃ r : ℕ → B → discSeries κ K, ∀ n : ℕ,
      (∑ j, S (r n j) * z j) =
        (∑ j, S (b n j) * z j) + constDisc ι c * (∑ j, S (r (n+1) j) * z j) := by
  choose r hr using fun j => series_rec hs (fun i => b i j)
  refine ⟨fun n j => r j n,fun n => ?_⟩
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    dsimp only
    rw [hr j n,map_add,map_mul,hS.const,add_mul,mul_assoc]

theorem finite_lift [Fintype ι] [CompleteSpace K] (hc : c ≠ 0) (hs : ‖c‖ < 1)
    (hS : substitution y S) (hz : generatesResidues I y z) (f : discSeries ι K) :
    nearSpan S z I f := by
  obtain ⟨a,w,ha,hw,hh⟩ := finite_approximations hc hs hS hz
  choose b d g he using hh
  let u (n : ℕ) := g^[n] f
  obtain ⟨r,hr⟩ := sum_rec hS ha (fun i => b (u i)) z
  have hid : substitution (axis K) (RingHom.id (discSeries ι K)) := by
    intro P;rw [RingHom.id_apply,discPoly_eq]
  obtain ⟨s,hse⟩ := sum_rec hid ha (fun i => d (u i)) w
  simp only [RingHom.id_apply] at hse
  have ht (i : ℕ) : u i =
      (∑ j, S (b (u i) j) * z j) + (∑ j, d (u i) j * w j) + constDisc ι a * u (i+1) := by
    rw [show u (i+1) = g (u i) from Function.iterate_succ_apply' _ _ _]
    exact he _
  let v (i) := u i - (∑ j, S (r i j) * z j) - ∑ j, s i j * w j
  have hv : v 0 = 0 := by
    refine series_zero_tail ha v fun i => ?_
    unfold v
    rw [ht i,hr i,hse i]
    ring
  refine ⟨r 0,?_⟩
  change u 0 - (∑ j, S (r 0 j) * z j) ∈ I
  rw [sub_eq_zero.mp hv]
  exact I.sum_mem fun j _ => I.mul_mem_left _ (hw j)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
