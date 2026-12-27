module

public import Gromov.CurvedNonlinear.Remaining.CorrectionOrders

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ}

    {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

def directions (P : Ideal (Pol n q)) : Set (Ideal (Symb n q)) :=
  {J | J.IsPrime ∧ ann n q ≤ J ∧ baseIdeal J = P ∧ nonzero J}

abbrev toField (_hp : P.IsPrime) : Pol n q →+* FractionRing (Pol n q ⧸ P) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk P)

lemma extend_direction (hp : P.IsPrime) (hj : J.IsPrime) (hb : baseIdeal J = P) :
    ∃ B : Ideal (MvPolynomial (Fin n) (FractionRing (Pol n q ⧸ P))),
      B.IsPrime ∧ B.comap (MvPolynomial.map (toField hp)) = J := by
  obtain ⟨K,hK,φ,hφ⟩ := Graded.fraction J hj
  let r := φ.comp (C : Pol n q →+* Symb n q)
  have he : RingHom.ker r = P := by
    rw [← hb]
    ext a
    exact hφ (C a)
  have hl : ∀ a ∈ P, r a = 0 := fun _ h => he.ge h
  let g : FractionRing (Pol n q ⧸ P) →+* K :=
    IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal P hl he.le)
  let ψ := eval₂Hom g (fun i : Fin n => φ (X i))
  have eq : ψ.comp (MvPolynomial.map (toField hp)) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,map_C,ψ,eval₂Hom_C,toField,g,
        IsFractionRing.lift_algebraMap,Ideal.Quotient.lift_mk]
      rfl
    intro i
    simp only [RingHom.comp_apply,map_X,ψ,eval₂Hom_X']
  refine ⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_⟩
  ext a
  change (ψ.comp (MvPolynomial.map (toField hp))) a = 0 ↔ a ∈ J
  rw [eq,hφ]

theorem finite_directions (hp : P.IsPrime) :
    ∃ S : Set (Ideal (Symb n q)), S.Finite ∧ S ⊆ directions P ∧
      ∀ J ∈ directions P, ∃ L ∈ S, L ≤ J := by
  let K := FractionRing (Pol n q ⧸ P)
  let π := MvPolynomial.map (σ := Fin n) (toField hp)
  let A := (ann n q).map π
  have : IsNoetherianRing (MvPolynomial (Fin n) K) := MvPolynomial.isNoetherianRing
  let S := (fun L => Ideal.comap π L) '' A.minimalPrimes
  have hs : S.Finite := A.finite_minimalPrimes_of_isNoetherianRing.image _
  refine ⟨S ∩ directions P,hs.inter_of_left _,Set.inter_subset_right,?_⟩
  rintro J ⟨hj,ha,hb,i,hi⟩
  obtain ⟨B,hB,he⟩ := extend_direction hp hj hb
  have hl : A ≤ B := Ideal.map_le_iff_le_comap.mpr (ha.trans he.ge)
  obtain ⟨L,hL,hLB⟩ := Ideal.exists_minimalPrimes_le hl
  have hlj : L.comap π ≤ J := (Ideal.comap_mono (f := π) hLB).trans he.le
  refine ⟨L.comap π,⟨⟨L,hL,rfl⟩,hL.1.1.comap _,Ideal.map_le_iff_le_comap.mp hL.1.2,
    ?_,i,fun h => hi (hlj h)⟩,hlj⟩
  refine le_antisymm ((Ideal.comap_mono (f := C) hlj).trans hb.le) ?_
  intro a ha'
  change π (C a) ∈ L
  unfold π
  rw [map_C,toField,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr ha',
    map_zero,map_zero]
  exact L.zero_mem

variable {S : Set (Ideal (Symb n q))} {d : ℕ} {u v : Vec n q}

lemma singleDegree.const (h : singleDegree d u) (c : Pol n q) :
    singleDegree d ((C c : Symb n q) • u) := by
  intro j hj
  rw [exchange_entry] at hj
  exact h j (right_ne_zero_of_mul hj)

lemma adjacent.const (h : adjacent P d u v) (c : Pol n q) :
    adjacent P d ((C c : Symb n q) • u) ((C c : Symb n q) • v) :=
  ⟨h.1.const c,h.2.1.const c,h.2.2.1.const c,(vanished P).smul_mem _ h.2.2.2⟩

lemma adjacent.add {x y : Vec n q} (h : adjacent P d u v) (g : adjacent P d x y) :
    adjacent P d (u+x) (v+y) :=
  ⟨h.1.add g.1,h.2.1.add g.2.1,h.2.2.1.add g.2.2.1,
    (vanished P).add_mem h.2.2.2 g.2.2.2⟩

def scalarAt (n q : ℕ) (t : ℚ) : Symb n q := C (algebraMap ℚ (Pol n q) t)

lemma one_scalar (L : Submodule (Symb n q) (Vec n q)) (h : u ∉ L ∨ v ∉ L) :
    Set.Subsingleton {t : ℚ | u + scalarAt n q t • v ∈ L} := by
  intro t ht r hr
  by_contra he
  have hh : (scalarAt n q t - scalarAt n q r) • v ∈ L := by
    have := L.sub_mem ht hr
    rw [add_sub_add_left_eq_sub] at this
    have ee : (scalarAt n q t - scalarAt n q r) • v =
        scalarAt n q t • v - scalarAt n q r • v := by
      funext s
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sub_mul]
    rw [ee]
    exact this
  have hu : IsUnit (scalarAt n q t - scalarAt n q r) := by
    unfold scalarAt
    rw [← map_sub,← map_sub]
    exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map (algebraMap ℚ (Pol n q))).map C
  obtain ⟨z,hz⟩ := hu.exists_left_inv
  have hv := L.smul_mem z hh
  rw [← mul_smul,hz,one_smul] at hv
  exact h.elim (fun hn => hn ((L.add_mem_iff_left (L.smul_mem _ hv)).mp ht)) (fun hn => hn hv)

def detectsAll (P : Ideal (Pol n q)) (S : Set (Ideal (Symb n q))) (v : Vec n q) :=
  ∀ J ∈ S, ∀ hj : J.IsPrime, v ∉ killed P hj

lemma combine (hs : S.Finite)
    (hver : ∀ J ∈ S, ∀ hj : J.IsPrime, u ∉ killed P hj ∨ v ∉ killed P hj) :
    ∃ t : ℚ, detectsAll P S (u + scalarAt n q t • v) := by
  let B (J : Ideal (Symb n q)) := {t : ℚ | ∃ hj : J.IsPrime, u + scalarAt n q t • v ∈ killed P hj}
  have hb : (⋃ J ∈ S, B J).Finite := by
    apply hs.biUnion
    intro J hJ
    apply Set.Subsingleton.finite
    rintro a ⟨hj,ha⟩ b ⟨_,hb⟩
    exact one_scalar _ (hver J hJ hj) ha hb
  obtain ⟨t,ht⟩ := hb.exists_notMem
  exact ⟨t,fun J hJ hj hv => ht (Set.mem_biUnion hJ ⟨hj,hv⟩)⟩

lemma simultaneous (hs : S.Finite) (hS : S ⊆ directions P)
    (hh : ∀ J ∈ S, ∀ hj : J.IsPrime, visible P hj d) :
    ∃ u v, adjacent P d u v ∧ detectsAll P S v := by
  induction S,hs using Set.Finite.induction_on with
  | empty =>
    have h0 (d : ℕ) : singleDegree d (0 : Vec n q) := fun j he => (he rfl).elim
    exact ⟨0,0,⟨Graded.Pair.zero,h0 _,h0 _,fun _ => P.zero_mem⟩,fun _ h => h.elim⟩
  | @insert J T _ ht ih =>
    have hj := (hS (Set.mem_insert J T)).1
    obtain ⟨x,y,hxy,hx,hy,_,hz,he⟩ := hh J (Set.mem_insert J T) hj
    have hg : adjacent P d x y := ⟨hxy,hx,hy,hz⟩
    obtain ⟨a,b,ha,hb⟩ := ih (fun _ hl => hS (Set.mem_insert_of_mem _ hl))
      (fun L hl => hh L (Set.mem_insert_of_mem _ hl))
    have hw : ∀ L ∈ insert J T, ∀ hl : L.IsPrime, b ∉ killed P hl ∨ y ∉ killed P hl := by
      rintro L (rfl|hl) hp
      · exact .inr he
      exact .inl (hb L hl hp)
    obtain ⟨t,ht'⟩ := combine (ht.insert J) hw
    exact ⟨_,_,ha.add (hg.const (algebraMap ℚ _ t)),ht'⟩

theorem uniform_orders (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) :
    ∃ d, ∀ k ≥ d, ∃ u v, adjacent P k u v ∧ detectsAll P (directions P) v := by
  obtain ⟨S,hs,hS,hcover⟩ := finite_directions hp
  have hb : ∀ J : ↥S, ∃ d, ∀ k ≥ d, visible P (hS J.property).1 k := by
    intro J
    obtain ⟨hj,ha,he,hz⟩ := hS J.property
    exact (correction_orders hn hq ht hj he hz).mp ha
  choose D hD using hb
  have : Finite ↥S := hs
  obtain ⟨d,hd⟩ := (Set.finite_range D).exists_le
  refine ⟨d,fun k hk => ?_⟩
  obtain ⟨u,v,hv,he⟩ := simultaneous (P := P) (d := k) hs hS
    (fun J hJ _ => hD ⟨J,hJ⟩ k ((hd _ (Set.mem_range_self ⟨J,hJ⟩)).trans hk))
  refine ⟨u,v,hv,?_⟩
  intro J hj hP
  obtain ⟨L,hL,hjL⟩ := hcover J hj
  rintro ⟨a,ha,hw⟩
  exact he L hL (hS hL).1 ⟨a,fun ht => ha (hjL ht),hw⟩

lemma survives_at {hj : J.IsPrime} (hb : baseIdeal J = P) (hv : v ∉ killed P hj) :
    survives P v := by
  intro a ha w hw he
  apply hv
  have hc : C a ∉ J := by
    intro ht
    apply ha
    rw [← hb]
    exact ht
  exact ⟨C a,hc,Submodule.mem_sup.mpr ⟨w,hw,_,he,add_sub_cancel _ _⟩⟩

def uniformLoss (P : Ideal (Pol n q)) :=
  ∃ d, ∀ k ≥ d, ∃ u v, adjacent P k u v ∧ u ≠ 0 ∧ survives P v ∧ detectsAll P (directions P) v

theorem uniform_criterion (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) : I n q ≤ P ↔ uniformLoss P := by
  constructor
  · intro hi
    obtain ⟨L,hL,p,ξ,he,hξ,ha⟩ := supported hn hq hp hi ht
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
    have hj : RingHom.ker (eval₂Hom p ξ) ∈ directions P :=
      ⟨RingHom.ker_isPrime _,fun _ hf => ha _ hf,(projection (p := p) (ξ := ξ) rfl).symm.trans he,
        i,by rw [RingHom.mem_ker,eval₂Hom_X']; exact hi⟩
    obtain ⟨d,hd⟩ := uniform_orders hn hq hp ht
    refine ⟨d,fun k hk => ?_⟩
    obtain ⟨u,v,hh,hv⟩ := hd k hk
    have he' := hv _ hj hj.1
    refine ⟨u,v,hh,?_,survives_at hj.2.2.1 he',hv⟩
    rintro rfl
    exact he' (le_sat _ _ (Submodule.mem_sup_left hh.1.drop))
  rintro ⟨d,hd⟩
  obtain ⟨u,v,hh,hu,hv,_⟩ := hd d le_rfl
  exact loss_forces ⟨d,u,v,hh.1,hh.2.1,hh.2.2.1,hu,hh.2.2.2,hv⟩

theorem uniform_flat (hn : 0 < n) (hq : slots n < q) :
    flatMap n q ≠ 0 ↔ uniformLoss (Dilation.zeroPrime n q) := by
  have hp : (Dilation.zeroPrime n q).IsPrime := RingHom.ker_isPrime Dilation.project
  have ht : ¬Ambient.Tests (Dilation.zeroPrime n q) := by
    rintro ⟨a,t,ha,_⟩
    exact (ha 0).2.2.1 (Dilation.zero_mobile n q _ _ (ha 0).1 _ (ha 0).2.1)
  exact (map_criterion hn hq hp ht).symm.trans (uniform_criterion hn hq hp ht)

theorem uniform_twelve (h : ¬Case42 12 79) :
    (uniformLoss (Dilation.zeroPrime 12 79) ∧ StationaryAt 12 79 2) ∨
    (flatMap 12 79 = 0 ∧ ∃ P : Ideal (Pol 12 79), MovingLoss P ∧ uniformLoss P ∧
      ∀ Q ∈ (I 12 79).minimalPrimes, Q ≤ P → jump P Q 2 1 ∨ jump P Q 3 1 ∨ jump P Q 3 2) := by
  have hn : 0 < 12 := by decide
  have hq : slots 12 < 79 := by decide
  rcases twelve h with ⟨he,hs⟩|⟨he,P,hP,hj⟩
  · exact .inl ⟨(uniform_flat hn hq).mp he,hs⟩
  obtain ⟨hp,hi,ht⟩ := hP.1.1
  exact .inr ⟨he,P,hP,(uniform_criterion hn hq hp ht).mp hi,hj⟩

theorem uniform_reduction
    (flat : ∀ n q, HigherNullity n q → ¬uniformLoss (Dilation.zeroPrime n q))
    (moving : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q), MovingLoss P →
      ∀ d, ∃ k ≥ d, ∀ u v, adjacent P k u v →
        ∃ J ∈ directions P, ∃ hj : J.IsPrime, v ∈ killed P hj) :
    Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  have hn : 0 < n := by have := hq.2; omega
  have he : flatMap n q = 0 := by
    by_contra ht
    exact flat n q hq ((uniform_flat hn hq.1).mp ht)
  by_contra h
  obtain ⟨P,hP,_⟩ := components hn hq.1 h he
  obtain ⟨d,hd⟩ := uniform_orders hn hq.1 hP.1.1.1 hP.1.1.2.2
  obtain ⟨k,hk,hv⟩ := moving n q hq P hP d
  obtain ⟨u,v,hh,he'⟩ := hd k hk
  obtain ⟨J,hJ,hj,hz⟩ := hv u v hh
  exact he' J hJ hj hz

end Gromov.CurvedNonlinear.Characteristic
end
