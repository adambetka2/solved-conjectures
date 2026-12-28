module

public import Gromov.CurvedNonlinear.Tools.FormalSolution
public import Gromov.CurvedNonlinear.Tools.PlaneBound
public import Gromov.CurvedNonlinear.Tools.PlaneMotion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing

variable {n q b : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {D : Fin n → Derivation ℚ K K} {V : ValuationSubring K}
    {ρ : Pol n q →+* V} {P Q : Ideal (Pol n q)}

def pole (V : ValuationSubring K) (D : Fin n → Derivation ℚ K K) (b : ℕ) (x : K) :=
  x ∈ V ∧ ∃ l : List (Fin n), 0 < l.length ∧ l.length ≤ b ∧ repeatD D l x ∉ V

lemma no_pole {x : K} (hx : x ∈ V) (h : ¬pole V D b x) :
    x ∈ wordRing D V.toSubring b := by
  apply (finite_words _ _ _ _).mpr
  intro l hl
  by_cases hz : 0 < l.length
  · by_contra he
    exact h ⟨hx,l,hz,hl,he⟩
  rw [List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)]
  exact hx

def centered (V : ValuationSubring K) (p : Pol n q →+* K) (P : Ideal (Pol n q)) :=
  ∃ ρ : Pol n q →+* V, V.toSubring.subtype.comp ρ = p ∧ (maximalIdeal V).comap ρ = P

omit [CharZero K] in
lemma center_exists (hp : P.IsPrime) (hl : RingHom.ker p ≤ P) :
    ∃ V, centered V p P := by
  obtain ⟨V,ρ,hρ,hr⟩ := dominate hp hl p rfl
  refine ⟨V,ρ,hρ,?_⟩
  rw [← hr]
  ext f
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff]

def planeData (p : Pol n q →+* K) (D : Fin n → Derivation ℚ K K)
    (V : ValuationSubring K) (N : Fin n → Fin n → K) :=
  ChartPlane (Slice.rows p (horizontal q)) N ∧ (∀ i j, N i j ∈ V) ∧
  tracked D p (complementary N) ∧ Commutes D

def phaseData (p : Pol n q →+* K) (D : Fin n → Derivation ℚ K K)
    (V : ValuationSubring K) (a : K) (v : Fin n → K) (y : SymSlot n → K) :=
  Commutes D ∧ (∀ i f, D i (p f) = p (horizontal q i f)) ∧ Projective p D a v y ∧
  a ∈ V ∧ (∀ i, v i ∈ V) ∧ ∀ s, y s ∈ V

lemma moving_data (hf : Slice.Fractions p) (V : ValuationSubring K) :
    ∃ D N, planeData p D V N := by
  obtain ⟨N,hN,hi⟩ := integral_plane V (Slice.rows p (horizontal q))
  obtain ⟨D,hD⟩ := tracking hN
  exact ⟨D,N,hN,hi,hD,plane_commutes hf hN hD⟩

lemma stationary_data (hc : Commutes D) (hu : ∀ i f, D i (p f) = p (horizontal q i f))
    {Y : SymSlot n → K} (h : adjointSolution p D Y) (V : ValuationSubring K) :
    ∃ a v y, phaseData p D V a v y := by
  obtain ⟨f,y,hf,⟨s,hs⟩,hy⟩ := normalized_amplitude V h.1
  obtain ⟨c,w,ha,hw,hv⟩ := normalized_frequency V hf D
  refine ⟨c,(fun i => (w i : K)),(fun j => (y j : K)),hc,hu,?_,c.property,
    fun i => (w i).property,fun j => (y j).property⟩
  have ha' : (c : K) ≠ 0 := fun h => ha (Subtype.ext h)
  refine ⟨fun _ _ h => mul_left_cancel₀ ha' h,?_,⟨s,by simp [hs]⟩,
    normalized_transport h hf hy hv,normalized_closed hc hf hv⟩
  rcases hw with e|⟨i,e⟩
  · left; simp [e]
  right
  exact ⟨i,by simp [e]⟩

lemma plane_pole (hb : separates n q b) (ht : ¬Ambient.Tests P)
    (hm : RingHom.ker p ∈ (I n q).minimalPrimes)
    (hs : ¬Stable (horizontal q) (RingHom.ker p)) (hf : Slice.Fractions p)
    (hc : centered V p P) {N : Fin n → Fin n → K} (h : planeData p D V N) :
    ∃ i j, pole V D b (N i j) := by
  obtain ⟨ρ,hr,rfl⟩ := hc
  obtain ⟨hN,hi,hD,_⟩ := h
  obtain ⟨j,hj⟩ := plane_notzero hs hN
  by_contra! hh
  apply ht
  apply hb
  subst p
  exact Or.inl ⟨j,K,inferInstance,inferInstance,V.toSubring,maximalIdeal V,ρ,D,N,
    inferInstance,rfl,hD,plane_symmetric hN hD,plane_contains hf hm hN,hj,
    fun i k => no_pole (hi i k) (hh i k)⟩

lemma phase_pole (hb : separates n q b) (ht : ¬Ambient.Tests P) (hc : centered V p P)
    {a : K} {v : Fin n → K} {y : SymSlot n → K} (h : phaseData p D V a v y) :
    pole V D b a ∨ (∃ i, pole V D b (v i)) ∨ ∃ s, pole V D b (y s) := by
  obtain ⟨ρ,hr,rfl⟩ := hc
  obtain ⟨hd,hu,h,ha,hv,hy⟩ := h
  obtain ⟨s,hs⟩ := h.2.2.1
  have he : ∃ t : Option (Fin n), t.elim a v = 1 := by
    rcases h.2.1 with h|⟨i,h⟩
    · exact ⟨none,h⟩
    exact ⟨some i,h⟩
  obtain ⟨t,he⟩ := he
  by_contra! hh
  apply ht
  apply hb
  subst p
  exact Or.inr ⟨s,t,K,inferInstance,inferInstance,V.toSubring,maximalIdeal V,ρ,D,a,v,y,
    inferInstance,rfl,hd,hu,h,he,hs,no_pole ha hh.1,fun i => no_pole (hv i) (hh.2.1 i),
    fun j => no_pole (hy j) (hh.2.2 j)⟩

abbrev Frame (n : ℕ) (K : Type) :=
  (Fin n → Fin n → K) ⊕ (K × (Fin n → K) × (SymSlot n → K))

def admissibleFrame (p : Pol n q →+* K) (D : Fin n → Derivation ℚ K K)
    (V : ValuationSubring K) : Frame n K → Prop
  | .inl N => ¬Stable (horizontal q) (RingHom.ker p) ∧ Slice.Fractions p ∧ planeData p D V N
  | .inr (a,v,y) => phaseData p D V a v y

def hasPole (V : ValuationSubring K) (D : Fin n → Derivation ℚ K K) (b : ℕ) :
    Frame n K → Prop
  | .inl N => ∃ i j, pole V D b (N i j)
  | .inr (a,v,y) => pole V D b a ∨ (∃ i, pole V D b (v i)) ∨ ∃ s, pole V D b (y s)

def frameOver (Q P : Ideal (Pol n q)) (p : Pol n q →+* K)
    (D : Fin n → Derivation ℚ K K) (V : ValuationSubring K) (F : Frame n K) :=
  RingHom.ker p = Q ∧ centered V p P ∧ admissibleFrame p D V F

theorem frames_exist (hp : P.IsPrime) (hm : Q ∈ (I n q).minimalPrimes) (hl : Q ≤ P) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (u : Pol n q →+* L)
      (E : Fin n → Derivation ℚ L L) (A : ValuationSubring L) (F : Frame n L),
      frameOver Q P u E A F := by
  by_cases hs : Stable (horizontal q) Q
  · obtain ⟨L,hL,hC,u,E,Y,rfl,hc,hu,hy⟩ := stable_field hm hs
    obtain ⟨A,hA⟩ := center_exists hp hl
    obtain ⟨a,v,y,h⟩ := stationary_data hc hu hy A
    exact ⟨L,hL,hC,u,E,A,.inr (a,v,y),rfl,hA,h⟩
  obtain ⟨L,hL,u,rfl,hf⟩ := fraction_at Q hm.1.1
  have : CharZero L := (RingHom.charZero_iff
    (u.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨A,hA⟩ := center_exists hp hl
  obtain ⟨E,N,hN⟩ := moving_data hf A
  exact ⟨L,hL,this,u,E,A,.inl N,rfl,hA,hs,hf,hN⟩

theorem bounded_pole (hb : separates n q b) (ht : ¬Ambient.Tests P)
    (hm : Q ∈ (I n q).minimalPrimes) {F : Frame n K} (h : frameOver Q P p D V F) :
    hasPole V D b F := by
  obtain ⟨rfl,hc,h⟩ := h
  rcases F with N|⟨a,v,y⟩
  · exact plane_pole hb ht hm h.1 h.2.1 hc h.2.2
  exact phase_pole hb ht hc h

def singular (b : ℕ) (Q P : Ideal (Pol n q)) :=
  ∀ (L : Type) [Field L] [CharZero L] (u : Pol n q →+* L)
    (E : Fin n → Derivation ℚ L L) (A : ValuationSubring L) (F : Frame n L),
    frameOver Q P u E A F → hasPole A E b F

theorem pole_failure (hn : 0 < n) (hq : slots n < q) :
    ∃ b, separates n q b ∧ (¬Case42 n q →
      ∃ P : Ideal (Pol n q), Minimal bad P ∧ Slice.Tangential (horizontal q) P ∧
        ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P → Q < P ∧ ¬Bounded Q ∧ singular b Q P) := by
  obtain ⟨d,hd⟩ := finite_separation hn hq
  refine ⟨d,hd,fun h => ?_⟩
  obtain ⟨P,hP,_,ht,_⟩ := minimal_failure hn hq h
  obtain ⟨hp,_,hb⟩ := hP.1
  refine ⟨P,hP,ht,fun Q hm hl => ?_⟩
  have hu := Extension.bad_component hn hq (Extension.size hn hq)
    (show System (horizontal q) (Ambient.next q) (equations row) from
      ⟨next_product _,equations_closed _⟩) le_rfl hp hb hm hl
  exact ⟨lt_of_le_of_ne hl (fun he => hu (he.symm ▸ no_test_bound P hb)),
    hu,fun _ _ _ _ _ _ _ => bounded_pole hd hb hm⟩

open Gromov.CurvedNonlinear.Frontier in
theorem pole_reduction
    (h : ∀ n q, HigherNullity n q → ∀ b, separates n q b →
      ∀ P : Ideal (Pol n q), Minimal bad P → Slice.Tangential (horizontal q) P →
      ∃ Q ∈ (I n q).minimalPrimes, Q ≤ P ∧ ¬singular b Q P) : Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  by_contra he
  have hn : 0 < n := by have := hq.2; omega
  obtain ⟨d,hd,hh⟩ := pole_failure hn hq.1
  obtain ⟨P,hP,ht,hb⟩ := hh he
  obtain ⟨Q,hm,hl,hr⟩ := h n q hq d hd P hP ht
  exact hr (hb Q hm hl).2.2

end Gromov.CurvedNonlinear.Characteristic.Simple
end
