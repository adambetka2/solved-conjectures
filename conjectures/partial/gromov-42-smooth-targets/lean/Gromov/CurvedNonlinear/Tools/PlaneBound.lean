module

public import Gromov.CurvedNonlinear.Tools.LimitRing
public import Gromov.CurvedNonlinear.Tools.SpecializationTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Filter
open scoped Classical

variable {α : Type} {n q : ℕ} {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℚ (A i)]
    (B : ∀ i, Subring (A i)) (P : ∀ i, Ideal (B i)) (l : Ultrafilter α)
    (ρ : ∀ i, Pol n q →+* B i) (D : ∀ i, Fin n → Derivation ℚ (A i) (A i))
    (M : ∀ i, Fin n → Fin n → A i)

def planeAt (j : Fin n) (b : ℕ) (Q : Ideal (Pol n q)) :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (S : Subring R)
    (J : Ideal S) (r : Pol n q →+* S) (T : Fin n → Derivation ℚ R R)
    (N : Fin n → Fin n → R),
    J.IsPrime ∧ J.comap r = Q ∧ tracked T (S.subtype.comp r) (complementary N) ∧
    symmetric T N ∧ Contains (RingHom.ker (subspaceMap (S.subtype.comp r) N)) ∧
    N j j = 1 ∧ ∀ i k, N i k ∈ wordRing T S b

lemma family_tracked (h : ∀ i, tracked (D i) ((B i).subtype.comp (ρ i)) (complementary (M i))) :
    tracked (familyD D) (toFamily B ρ) (complementary (fun j k i => M i j k)) := by
  intro j f
  funext i
  rw [familyD_apply,Finset.sum_apply]
  simpa only [family_to,complementary,Pi.mul_apply,Pi.sub_apply,ite_apply,Pi.one_apply,
    Pi.zero_apply,RingHom.comp_apply] using h i j f

omit [∀ i, Algebra ℚ (A i)] in
lemma family_contains (h : ∀ i, Contains (RingHom.ker
    (subspaceMap ((B i).subtype.comp (ρ i)) (M i)))) :
    Contains (RingHom.ker (subspaceMap (toFamily B ρ) (fun j k i => M i j k))) := by
  intro c d hc
  apply family_zero
  intro i
  rw [subspace_map]
  exact h i c d hc

theorem plane_bound (hn : 0 < n) (hq : slots n < q) (j : Fin n) :
    ∃ (b : ℕ) (G : Finset (Piece n q)), ∀ Q, planeAt j b Q → ∃ z ∈ G, z.holds Q := by
  apply compact_bound
  intro T h
  unfold planeAt at h
  choose R hR hA S J r E N hJ he ht hs hc hj hm using h
  let l := Ultrafilter.of (atTop : Filter (RangeIndex n q))
  have hs' : symmetric (familyD E) (fun i k t => N t i k) :=
    fun i k m => funext fun t => hs t i k m
  have hh := plane_test hn hq (prime_limit S J l hJ)
    (ρ := toLimit S l r) (u := toFamily S r) rfl (family_tracked S r E N ht)
    hs' (family_contains S r N hc) ⟨j,funext hj⟩
      (fun i k => family_integral S l E Prod.fst range_bound fun t => hm t i k)
  rw [comap_limit] at hh
  simpa only [he] using hh

def phaseAt (s : SymSlot n) (t : Option (Fin n)) (b : ℕ) (Q : Ideal (Pol n q)) :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (S : Subring R)
    (J : Ideal S) (r : Pol n q →+* S) (T : Fin n → Derivation ℚ R R)
    (a : R) (v : Fin n → R) (y : SymSlot n → R),
    J.IsPrime ∧ J.comap r = Q ∧ Commutes T ∧
    (∀ i f, T i ((S.subtype.comp r) f) = (S.subtype.comp r) (horizontal q i f)) ∧
    Projective (S.subtype.comp r) T a v y ∧
    t.elim a v = 1 ∧ y s = 1 ∧ a ∈ wordRing T S b ∧
    (∀ i, v i ∈ wordRing T S b) ∧ ∀ i, y i ∈ wordRing T S b

variable {a : ∀ i, A i} {v : ∀ i, Fin n → A i} {y : ∀ i, SymSlot n → A i}

lemma family_projective (s : SymSlot n) (t : Option (Fin n))
    (h : ∀ i, Projective ((B i).subtype.comp (ρ i)) (D i) (a i) (v i) (y i))
    (hv : ∀ i, t.elim (a i) (v i) = 1) (hy : ∀ i, y i s = 1) :
    Projective (toFamily B ρ) (familyD D) a (fun j i => v i j) (fun j i => y i j) := by
  refine ⟨?_,?_,⟨s,funext hy⟩,?_,?_⟩
  · intro x z hh
    exact funext fun i => (h i).1 (congrFun hh i)
  · cases t with
    | none => exact Or.inl (funext hv)
    | some j => exact Or.inr ⟨j,funext hv⟩
  · intro k
    funext i
    simpa only [second,Pi.add_apply,Pi.mul_apply,Pi.zero_apply,Finset.sum_apply,familyD_apply,
      family_to,RingHom.comp_apply] using (h i).2.2.2.1 k
  intro j k
  exact funext fun i => (h i).2.2.2.2 j k

theorem phase_bound (hn : 0 < n) (hq : slots n < q) (s : SymSlot n) (t : Option (Fin n)) :
    ∃ (b : ℕ) (G : Finset (Piece n q)), ∀ Q, phaseAt s t b Q → ∃ z ∈ G, z.holds Q := by
  apply compact_bound
  intro T h
  unfold phaseAt at h
  choose R hR hA S J r E c w z hJ he hc hu ht hv hy ha hw hz using h
  let l := Ultrafilter.of (atTop : Filter (RangeIndex n q))
  have hs (i : Fin n) (f : Pol n q) :
      familyD E i (toFamily S r f) = toFamily S r (horizontal q i f) :=
    funext fun j => hu j i f
  have hh := projective_test hn hq (prime_limit S J l hJ)
    (ρ := toLimit S l r) (u := toFamily S r) rfl (family_commutes E hc) hs
    (family_projective S r E s t ht hv hy)
    (family_integral S l E Prod.fst range_bound ha)
    (fun i => family_integral S l E Prod.fst range_bound fun j => hw j i)
    (fun i => family_integral S l E Prod.fst range_bound fun j => hz j i)
  rw [comap_limit] at hh
  simpa only [he] using hh

lemma wordRing_mono {R : Type} [CommRing R] [Algebra ℚ R]
    (T : Fin n → Derivation ℚ R R) (S : Subring R) {b c : ℕ} (h : b ≤ c) :
    wordRing T S c ≤ wordRing T S b :=
  fun _ hx => (finite_words _ _ _ _).mpr fun l hl => (finite_words _ _ _ _).mp hx l (hl.trans h)

def chartAt (b : ℕ) (Q : Ideal (Pol n q)) :=
  (∃ j, planeAt j b Q) ∨ ∃ s t, phaseAt s t b Q

lemma plane_mono {j : Fin n} {b c : ℕ} (h : b ≤ c) {Q : Ideal (Pol n q)}
    (hp : planeAt j c Q) : planeAt j b Q := by
  obtain ⟨R,hR,hA,S,J,r,T,N,hJ,he,ht,hs,hc,hj,hm⟩ := hp
  exact ⟨R,hR,hA,S,J,r,T,N,hJ,he,ht,hs,hc,hj,fun i k => wordRing_mono T S h (hm i k)⟩

lemma phase_mono {s : SymSlot n} {t : Option (Fin n)} {b c : ℕ}
    (h : b ≤ c) {Q : Ideal (Pol n q)} (hp : phaseAt s t c Q) : phaseAt s t b Q := by
  obtain ⟨R,hR,hA,S,J,r,T,a,v,y,hJ,he,hc,hu,ht,hv,hy,ha,hw,hz⟩ := hp
  exact ⟨R,hR,hA,S,J,r,T,a,v,y,hJ,he,hc,hu,ht,hv,hy,wordRing_mono T S h ha,
    fun i => wordRing_mono T S h (hw i),fun i => wordRing_mono T S h (hz i)⟩

theorem chart_bound (hn : 0 < n) (hq : slots n < q) :
    ∃ (b : ℕ) (G : Finset (Piece n q)), ∀ Q : Ideal (Pol n q),
      chartAt b Q → ∃ z ∈ G, z.holds Q := by
  choose b G hb using plane_bound hn hq
  choose c H hc using fun st : SymSlot n × Option (Fin n) => phase_bound hn hq st.1 st.2
  refine ⟨max (Finset.univ.sup b) (Finset.univ.sup c),
    Finset.univ.biUnion G ∪ Finset.univ.biUnion H,fun Q h => ?_⟩
  rcases h with ⟨j,h⟩|⟨s,t,h⟩
  · have hl := (Finset.le_sup (f := b) (Finset.mem_univ j)).trans
      (le_max_left _ (Finset.univ.sup c))
    obtain ⟨z,hz,hz'⟩ := hb j Q (plane_mono hl h)
    exact ⟨z,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩),hz'⟩
  have hl := (Finset.le_sup (f := c) (Finset.mem_univ (s,t))).trans
    (le_max_right (Finset.univ.sup b) _)
  obtain ⟨z,hz,hz'⟩ := hc (s,t) Q (phase_mono hl h)
  exact ⟨z,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(s,t),Finset.mem_univ _,hz⟩),hz'⟩

lemma holds_tests {Q : Ideal (Pol n q)} {z : Piece n q} (hz : z.holds Q) :
    Ambient.Tests Q :=
  ⟨z.f,z.t,fun i => ⟨z.pos i,(hz.1 i).1,(hz.1 i).2,by simp⟩,hz.2⟩

def separates (n q b : ℕ) := ∀ Q : Ideal (Pol n q), chartAt b Q → Ambient.Tests Q

theorem finite_separation (hn : 0 < n) (hq : slots n < q) : ∃ b, separates n q b := by
  obtain ⟨b,_,h⟩ := chart_bound hn hq
  refine ⟨b,fun Q hQ => ?_⟩
  obtain ⟨_,_,hz⟩ := h Q hQ
  exact holds_tests hz

end Gromov.CurvedNonlinear.Characteristic.Simple
end
