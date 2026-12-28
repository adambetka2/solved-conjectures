module

public import Gromov.CurvedNonlinear.Tools.TaylorReflection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {P : Ideal (Pol n q)} {K : Type} [Field K]
    (p : Pol n q →+* K) (W : Submodule (Pol n q) (Row n q))

abbrev vanishing (p : Pol n q →+* K) := depthIdeal (horizontal q) p

def finiteRows : Submodule (Pol n q) (Row n q) where
  carrier := {w | ∃ k, vanishing p k ≤ rowIdeal W w}
  zero_mem' := ⟨0,fun _ _ => mem_row.mpr (by simp)⟩
  add_mem' := by
    rintro u v ⟨k,hk⟩ ⟨d,hd⟩
    refine ⟨max k d,fun a ha => mem_row.mpr ?_⟩
    rw [smul_add]
    exact W.add_mem (mem_row.mp (hk (depth_mono _ _ (le_max_left _ _) ha)))
      (mem_row.mp (hd (depth_mono _ _ (le_max_right _ _) ha)))
  smul_mem' := by
    rintro a u ⟨k,hk⟩
    refine ⟨k,fun f hf => mem_row.mpr ?_⟩
    rw [smul_comm]
    exact W.smul_mem _ (mem_row.mp (hk hf))

variable {p W} {w : Row n q} {k : ℕ}

lemma next_bound (hs : System (horizontal q) (Ambient.next q) W)
    (hw : vanishing p k ≤ rowIdeal W w) (i : Fin n) :
    vanishing p (k+1) ≤ rowIdeal W (Ambient.next q i w) := by
  intro f hf
  have he := hs.closed i _ (mem_row.mp (hw (depth_mono _ _ (Nat.le_succ _) hf)))
  rw [next_product] at he
  exact mem_row.mpr ((W.add_mem_iff_right (mem_row.mp (hw (shift_depth _ _ hf i)))).mp he)

lemma finite_system (hs : System (horizontal q) (Ambient.next q) W) :
    System (horizontal q) (Ambient.next q) (finiteRows p W) := by
  refine ⟨next_product _,?_⟩
  rintro i v ⟨k,hk⟩
  exact ⟨_,next_bound hs hk i⟩

theorem finite_all (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) : finiteRows p W = ⊤ := by
  have hw : W ≤ finiteRows p W :=
    fun w hw => ⟨0,fun a _ => mem_row.mpr (W.smul_mem a hw)⟩
  have hh : ¬scalars (finiteRows p W) ≤ P := by
    intro hi
    have hl := h.2 ⟨finite_system h.1.1,h.1.2.1.trans hw,hi⟩ hw
    obtain ⟨w,hn,he⟩ := common_kernel hpr h
    apply hn
    apply hl
    exact ⟨1,fun a ha => (he.trans hp.symm).ge ((depth_one _ _).mp ha)⟩
  have he : ∀ s, valueRow q s ∈ finiteRows p W := by
    intro s
    by_contra hn
    apply hh
    intro a ha
    by_contra haz
    obtain ⟨k,hk⟩ := ha s
    apply hn
    refine ⟨k,fun f hf => mem_row.mpr ?_⟩
    apply cancellation hpr h (fun hu => haz ((support hpr h).2 hu))
    rw [smul_comm]
    exact mem_row.mp (hk hf)
  apply top_unique
  intro w _
  apply distribute
  intro s d
  apply Submodule.smul_mem
  obtain ⟨l,hl⟩ := cell_word (q := q) s d
  rw [hl]
  clear hl
  induction l with
  | nil => exact he s
  | cons i l ih => exact (finite_system h.1.1).closed i _ ih

theorem linear_bound (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) :
    ∃ b, ∀ (s : SymSlot n) (l : List (Fin n)),
      vanishing p (b+l.length) ≤ rowIdeal W (word (Ambient.next q) l (valueRow q s)) := by
  classical
  have he (s : SymSlot n) : ∃ k, vanishing p k ≤ rowIdeal W (valueRow q s) := by
    change valueRow q s ∈ finiteRows p W
    rw [finite_all hpr h hp]
    exact Submodule.mem_top
  choose k hk using he
  refine ⟨Finset.univ.sup k,fun s l => ?_⟩
  induction l with
  | nil => exact (depth_mono _ _ (Finset.le_sup (Finset.mem_univ s))).trans (hk s)
  | cons i l ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact next_bound h.1.1 ih i

def invisibleRows (p : Pol n q →+* K) (b : ℕ) :=
  Submodule.span (Pol n q) {w | ∃ (s : SymSlot n) (l : List (Fin n))
    (a : Pol n q), a ∈ vanishing p (b+l.length) ∧
      w = a • word (Ambient.next q) l (valueRow q s)}

theorem invisible_bound (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) :
    ∃ b, invisibleRows p b ≤ W := by
  obtain ⟨b,hb⟩ := linear_bound hpr h hp
  refine ⟨b,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨s,l,a,ha,rfl⟩
  exact mem_row.mp (hb s l ha)

theorem order_kernel (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) :
    ∃ b s, ∀ d (u : Row n q), u ∈ W → atOrder d u →
      ∀ a : Pol n q, p a ≠ 0 →
        ∃ j, u j - a * valueRow q s j ∉ vanishing p (b+d) := by
  obtain ⟨b,hb⟩ := linear_bound hpr h hp
  have he : ¬∀ s, valueRow q s ∈ W :=
    fun he => hpr.one_notMem (h.1.2.2 (show Clears W (valueRow q) 1 from fun s =>
      by rw [one_smul]; exact he s))
  obtain ⟨s,hs⟩ := not_forall.mp he
  refine ⟨b,s,fun d u hu ht a ha => ?_⟩
  by_contra! hA
  have hv : u - a • valueRow q s ∈ W := by
    apply distribute
    intro t m
    by_cases hz : (u - a • valueRow q s) (t,m) = 0
    · simp [hz]
    have hl : ∃ l : List (Fin n), l.length ≤ d ∧
        cell q t m = word (Ambient.next q) l (valueRow q t) := by
      by_cases hg : u (t,m) = 0
      · by_cases hm : m = 0
        · subst m
          exact ⟨[],Nat.zero_le _,rfl⟩
        apply False.elim
        apply hz
        rw [sub_apply,hg,smul_apply,valueRow,Finsupp.single_eq_of_ne
          (Ne.symm (show (s,(0 : MI n)) ≠ (t,m) from fun he => hm (congrArg Prod.snd he.symm))),smul_zero,sub_zero]
      exact ht (t,m) hg
    obtain ⟨l,hl,hv⟩ := hl
    rw [hv,sub_apply,smul_apply,smul_eq_mul]
    exact mem_row.mp (hb t l (depth_mono _ _ (Nat.add_le_add_left hl b) (hA (t,m))))
  exact hs (cancellation hpr h (fun hh => ha (hp.ge hh)) ((W.sub_mem_iff_right hu).mp hv))

theorem formal_gap [CharZero K] (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) (hf : Slice.Fractions p) :
    ∃ b s, ∀ d (u : Extension.Rows n (coeffRing n K)),
      (∀ k (J : Ideal (coeffRing n K)), reflects p (expand p) k J →
        ∃ a v, p a ≠ 0 ∧ v ∈ W ∧ atOrder d v ∧
          ∀ j, expand p a * u j - expand p (v j) ∈ J) →
      ∃ j, u j - expand p (valueRow q s j) ∉
        depthIdeal shift MvPowerSeries.constantCoeff (b+d) := by
  obtain ⟨b,s,hs⟩ := order_kernel hpr h hp
  refine ⟨b,s,fun d u hu => ?_⟩
  by_contra! he
  have hr : MvPowerSeries.constantCoeff.comp (expand p) = p :=
    RingHom.ext fun a => by rw [RingHom.comp_apply,expand,Slice.pull,Slice.base_const]
  obtain ⟨z,hz,hz'⟩ := axes (horizontal q) p hf
  let D := fun i : ↥z => horizontal q i.val
  let E := fun i : ↥z => shift (K := K) i.val
  have ht : ∀ i f, E i (expand p f) = expand p (D i f) := fun i => shift_expand i.val
  obtain ⟨y,c,hy⟩ := full_projection D p E _ _ hr ht hf hz'
  let J := depthIdeal E MvPowerSeries.constantCoeff (b+d)
  have hj : reflects p (expand p) (b+d) J := by
    refine ⟨fun a ha => detect_depth _ p commute hz (transport_depth D p E _ _ hr ht ha),?_⟩
    intro x
    obtain ⟨v,g,hv,hg⟩ := dense p E _ _ (fun i j => shift_commutes i.val j.val) hr hf hy (b+d) x
    exact ⟨v,g,by rw [← hr]; exact hv,hg⟩
  obtain ⟨a,v,ha,hv,hd,hj'⟩ := hu (b+d) J hj
  obtain ⟨j,hne⟩ := hs d v hv hd a ha
  apply hne
  apply hj.1
  have hsub : u j - expand p (valueRow q s j) ∈ J := by
    intro l hl
    have hh (f : coeffRing n K) :
        repeatD E l f = repeatD shift (l.map Subtype.val) f := by
      clear hl
      induction l generalizing f with
      | nil => rfl
      | cons i l ih => exact ih _
    rw [hh]
    exact he j _ (by simpa)
  rw [map_sub,map_mul]
  have hc := J.sub_mem (J.mul_mem_left (expand p a) hsub) (hj' j)
  rwa [mul_sub,sub_sub_sub_cancel_left] at hc

def boundedRows (W : Submodule (Pol n q) (Row n q)) (d : ℕ) :
    Submodule (Pol n q) (Row n q) where
  carrier := {u | u ∈ W ∧ atOrder d u}
  zero_mem' := ⟨W.zero_mem,by simp [atOrder]⟩
  add_mem' := fun {x y} hx hy => ⟨W.add_mem hx.1 hy.1,hx.2.add hy.2⟩
  smul_mem' := fun a _ h => ⟨W.smul_mem a h.1,h.2.smul a⟩

def tableGap [CharZero K] (p : Pol n q →+* K) (b : ℕ) (s : SymSlot n) :=
  ∀ d, ∀ u ∈ extended (expand p) (boundedRows (equations row) d),
    ∃ j, u j - expand p (valueRow q s j) ∉
      depthIdeal shift MvPowerSeries.constantCoeff (b+d)

theorem gap_at_minimal [CharZero K] (hm : RingHom.ker p ∈ (I n q).minimalPrimes)
    (hf : Slice.Fractions p) : ∃ b s, tableGap p b s := by
  obtain ⟨W,hW⟩ := maximal_system hm.1.2
  obtain ⟨hs,hl⟩ := support hm.1.1 hW
  have he : RingHom.ker p = (scalars W).radical :=
    le_antisymm (hm.2 ⟨hs.1.1,fun a ha => hs.1.2 (fun s => hW.1.2.1 (ha s))⟩ hl) hl
  obtain ⟨b,s,hb⟩ := formal_gap hm.1.1 hW he hf
  refine ⟨b,s,fun d u hu => hb d u ?_⟩
  obtain ⟨_,ht⟩ := lift_order p hu
  intro k J hJ
  obtain ⟨a,v,ha,hv,_,he⟩ := ht k J hJ
  exact ⟨a,v,ha,hW.1.2.1 hv.1,hv.2,he⟩

theorem gap_proper [CharZero K] {b : ℕ} {s : SymSlot n} (hg : tableGap p b s) :
    Extension.ideal (expand p) ≠ ⊤ := by
  intro h
  have he (z) (hz : z ∈ Extension.systemRows (expand p)) :
      ∃ d, z ∈ extended (expand p) (boundedRows (equations row) d) := by
    have hm : Monotone (fun d => extended (expand p) (boundedRows (equations row) d)) :=
      fun _ _ h => Submodule.span_mono (Set.image_mono (fun _ hx => ⟨hx.1,hx.2.mono h⟩))
    unfold Extension.systemRows at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x,hx,rfl⟩ := hw
      obtain ⟨d,hd⟩ := finite_order x
      exact ⟨d,Submodule.subset_span ⟨x,⟨Submodule.subset_span hx,hd⟩,rfl⟩⟩
    | zero => exact ⟨0,Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨d,hd⟩ := hx
      obtain ⟨e,he⟩ := hy
      exact ⟨max d e,Submodule.add_mem _ (hm (le_max_left _ _) hd) (hm (le_max_right _ _) he)⟩
    | smul a x _ hx =>
      obtain ⟨d,hd⟩ := hx
      exact ⟨d,Submodule.smul_mem _ a hd⟩
  obtain ⟨d,hd⟩ := he (Extension.readRow (expand p) (valueRow q s)) (by
    rw [system_top (lift p) h]; exact Submodule.mem_top)
  obtain ⟨j,hj⟩ := hg d _ hd
  exact hj (by rw [Extension.read_apply,sub_self]; exact Ideal.zero_mem _)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
