module

public import Gromov.CurvedNonlinear.Tools.AdjointFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

variable {P : Ideal (Pol n q)}

def diffAxis (q : ℕ) (i : Fin n) (G : Symb n q) := dx (horizontal q i) G

lemma axis (i : Fin n) :
    poisson (horizontal q) (X i) = diffAxis q i := by
  classical
  funext G
  simp [poisson,dx_X,pderiv_X,Pi.single_apply,ite_mul,diffAxis]

structure Probe (n q : ℕ) where
  c : Weight n q
  d : Weight n q
  normal : Normal c
  fixedC : Frozen U c
  fixedD : Frozen U d
  order : ℕ

def Probe.read (a : Probe n q) (i : Fin n) :=
  (diffAxis q i)^[a.order] (minor U H Sym2.mk a.c a.d)

theorem axis_escape (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0) (i : Fin n) :
    ∃ a : Probe n q, eval₂Hom p ξ (a.read i) ≠ 0 := by
  have hf : (X i : Symb n q) ∈ Coisotropic.low n q := fun _ _ _ _ => dx_X _ _
  have hv : (fun j => eval₂Hom p ξ (pderiv j (X i))) ≠ 0 := by
    intro h
    simpa using congrFun h i
  obtain ⟨c,d,k,hc,hc',hd,h⟩ := escape hn hq ht hz hf hv
  rw [axis] at h
  exact ⟨⟨c,d,hc,hc',hd,k⟩,h⟩

def table (i : Fin n) (T : Finset (Probe n q)) : Ideal (Symb n q) :=
  Ideal.span ((fun a => Probe.read a i) '' (T : Set (Probe n q)))

def fullTable (q : ℕ) (i : Fin n) : Ideal (Symb n q) :=
  Ideal.span (Set.range fun a : Probe n q => a.read i)

lemma table_mono (i : Fin n) {S T : Finset (Probe n q)} (h : S ⊆ T) :
    table i S ≤ table i T :=
  Ideal.span_mono (Set.image_mono h)

lemma finite_table (i : Fin n) {G : Symb n q} (hg : G ∈ fullTable q i) :
    ∃ T : Finset (Probe n q), G ∈ table i T := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨{a},Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_singleton_self _))⟩
  | zero => exact ⟨∅,Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S,hs⟩ := hx
    obtain ⟨T,ht⟩ := hy
    exact ⟨S ∪ T,Ideal.add_mem _ (table_mono i Finset.subset_union_left hs)
      (table_mono i Finset.subset_union_right ht)⟩
  | smul a x _ hx =>
    obtain ⟨T,ht⟩ := hx
    exact ⟨T,Submodule.smul_mem _ a ht⟩

def invisible (P : Ideal (Pol n q)) : Ideal (Symb n q) :=
  RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P))

lemma invisible_iff {G : Symb n q} :
    G ∈ invisible P ↔ ∀ m, G.coeff m ∈ P := by
  rw [invisible,RingHom.mem_ker]
  constructor
  · intro h m
    rw [← Ideal.Quotient.eq_zero_iff_mem,← coeff_map,h]
    rfl
  · intro h
    ext m
    rw [coeff_map,Ideal.Quotient.eq_zero_iff_mem.mpr (h m)]
    rfl

theorem fiber_power (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (i j : Fin n) :
    ∃ c ∉ P, ∃ d : ℕ, C c * X j ^ d ∈ fullTable q i ⊔ invisible P := by
  let B := fullTable q i ⊔ invisible P
  by_contra h
  have hd : Disjoint (B : Set (Symb n q)) (powers hp j) := by
    rw [Set.disjoint_left]
    rintro _ hw ⟨c,hc,d,rfl⟩
    exact h ⟨c,hc,d,hw⟩
  obtain ⟨J,hj,hl,he⟩ := Ideal.exists_le_prime_disjoint B (powers hp j) hd
  obtain ⟨L,hL,φ,hk⟩ := Graded.fraction J hj
  have : CharZero L := (RingHom.charZero_iff
    (φ.comp (algebraMap ℚ (Symb n q))).injective).mp inferInstance
  let r := φ.comp (C : Pol n q →+* Symb n q)
  let η := fun t : Fin n => φ (X t)
  have hr : RingHom.ker r = P := by
    ext a
    rw [RingHom.mem_ker,show r a = φ (C a) from rfl,hk]
    refine ⟨fun ha => by
      by_contra hh
      exact Set.disjoint_left.mp he ha ⟨a,hh,0,by simp⟩,fun ha => hl (Submodule.mem_sup_right ?_)⟩
    rw [invisible,RingHom.mem_ker,map_C,Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  have hz : η ≠ 0 := fun hh =>
    Set.disjoint_left.mp he ((hk _).mp (congrFun hh j)) ⟨1,hp.one_notMem,1,by simp⟩
  obtain ⟨a,ha⟩ := axis_escape hn hq (p := r) (by rwa [hr]) hz i
  have hh : eval₂Hom r η = φ := by
    ext <;> simp [r,η]
  rw [hh] at ha
  exact ha ((hk _).mpr (hl (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self a)))))


open Filter

lemma lim_tests {α : Type} (p : α → Ideal (Pol n q)) (u : Ultrafilter α)
    (ht : ∀ a, ¬Ambient.Tests (p a)) : ¬Ambient.Tests (Surface.lim p u) := by
  rintro ⟨f,t,hf,hs⟩
  let z : Ambient.Piece n q := ⟨f,t,fun i => (hf i).1⟩
  have hz : z.holds (Surface.lim p u) := ⟨fun i => ⟨(hf i).2.1,(hf i).2.2.1⟩,hs⟩
  obtain ⟨a,ha⟩ := (Ambient.transfer p u z hz).exists
  exact ht a ⟨f,t,fun i => ⟨(hf i).1,(ha.1 i).1,(ha.1 i).2,by simp⟩,ha.2⟩

lemma lim_zero {α : Type} (p : α → Ideal (Pol n q)) (u : Ultrafilter α)
    {G : Symb n q} (hg : G ∈ invisible (Surface.lim p u)) :
    ∀ᶠ a in (u : Filter α), G ∈ invisible (p a) := by
  have hh (m : ↥G.support) : ∀ᶠ a in (u : Filter α), G.coeff m.val ∈ p a :=
    invisible_iff.mp hg _
  refine (eventually_all.mpr hh).mono ?_
  intro a ha
  apply invisible_iff.mpr
  intro m
  by_cases hm : m ∈ G.support
  · exact ha ⟨m,hm⟩
  rw [notMem_support_iff.mp hm]
  exact Ideal.zero_mem _

theorem uniform_power (hn : 0 < n) (hq : slots n < q) (i j : Fin n) :
    ∃ (T : Finset (Probe n q)) (d : ℕ), ∀ P : Ideal (Pol n q),
      P.IsPrime → ¬Ambient.Tests P → ∃ c ∉ P, C c * X j ^ d ∈ table i T ⊔ invisible P := by
  classical
  by_contra! h
  let α := Finset (Probe n q) × ℕ
  choose p hp ht hm using fun a : α => h a.1 a.2
  let u := Ultrafilter.of (atTop : Filter α)
  obtain ⟨c,hc,d,hd⟩ := fiber_power hn hq (Surface.prime_lim p u hp) (lim_tests p u ht) i j
  obtain ⟨f,hf,g,hg,he⟩ := Submodule.mem_sup.mp hd
  obtain ⟨T,hT⟩ := finite_table i hf
  have ha : ∀ᶠ a in (u : Filter α), (T,d) ≤ a :=
    (eventually_ge_atTop (T,d)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a,⟨hs,hk⟩,hc',hg'⟩ := (ha.and ((Surface.out_lim p u hc).and (lim_zero p u hg))).exists
  apply hm a c hc'
  have hw : C c * X j ^ d ∈ table i a.1 ⊔ invisible (p a) :=
    Submodule.mem_sup.mpr ⟨f,table_mono i hs hT,g,hg',he⟩
  rw [show a.2 = d + (a.2-d) from (Nat.add_sub_of_le hk).symm,pow_add,← mul_assoc]
  exact Ideal.mul_mem_right _ _ hw

theorem uniform_axes (hn : 0 < n) (hq : slots n < q) :
    ∃ (T : Finset (Probe n q)) (d : ℕ), ∀ (i j : Fin n) (P : Ideal (Pol n q)),
      P.IsPrime → ¬Ambient.Tests P → ∃ c ∉ P, C c * X j ^ d ∈ table i T ⊔ invisible P := by
  classical
  choose T d h using fun a : Fin n × Fin n => uniform_power hn hq a.1 a.2
  let B := Finset.univ.biUnion T
  let D := Finset.univ.sup d
  refine ⟨B,D,fun i j P hp ht => ?_⟩
  obtain ⟨c,hc,he⟩ := h (i,j) P hp ht
  have hs : T (i,j) ⊆ B := Finset.subset_biUnion_of_mem T (Finset.mem_univ _)
  have hl : d (i,j) ≤ D := Finset.le_sup (f := d) (Finset.mem_univ _)
  refine ⟨c,hc,?_⟩
  rw [show D = d (i,j) + (D-d (i,j)) from (Nat.add_sub_of_le hl).symm,pow_add,← mul_assoc]
  exact Ideal.mul_mem_right _ _ (sup_le_sup_right (table_mono i hs) _ he)

end Gromov.CurvedNonlinear.Characteristic.Flow
end
