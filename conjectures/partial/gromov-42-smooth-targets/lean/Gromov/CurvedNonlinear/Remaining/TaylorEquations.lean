module

public import Gromov.CurvedNonlinear.Remaining.TaylorSupport
public import Gromov.Curved.Extension.Tests

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

def lift (p : Pol n q →+* K) : Extension.Horizontal (expand p) :=
  ⟨shift,shift_expand⟩

theorem unit_ideal (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) : Extension.ideal (expand p) = ⊤ := by
  let Y : Ideal (coeffRing n K) := RingHom.ker MvPowerSeries.constantCoeff
  have hy : Y.IsPrime := RingHom.ker_isPrime _
  have he : Y.comap (expand p) = RingHom.ker p := by
    ext a
    rw [Ideal.mem_comap,RingHom.mem_ker]
    change MvPowerSeries.constantCoeff (expand p a) = 0 ↔ _
    rw [expand,Slice.pull,Slice.base_const]
    rfl
  by_contra h
  have hl : Extension.ideal (expand p) ≤ Y := by
    intro a ha
    by_contra hn
    exact h (Ideal.eq_top_of_isUnit_mem _ ha (MvPowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr hn)))
  obtain ⟨Q,hQ,hQY⟩ := Ideal.exists_minimalPrimes_le hl
  apply Extension.contracted_unbounded hn hq (Extension.size hn hq) (lift p) hy
    (by rwa [he]) hQ hQY
  obtain ⟨L,hL,π,hπ,_⟩ := fraction_at Q hQ.1.1
  rw [← hπ]
  exact position_bound (no_test_bound _ ht) π

theorem system_top {S : Type} [CommRing S] [Algebra ℚ S] {ρ : Pol n q →+* S}
    (L : Extension.Horizontal ρ) (h : Extension.ideal ρ = ⊤) :
    Extension.systemRows ρ = ⊤ := by
  have h1 : (1 : S) ∈ Extension.ideal ρ := by rw [h]; exact Submodule.mem_top
  have hc (s : SymSlot n) (a : MI n) :
      Finsupp.single (s,a) 1 ∈ Extension.systemRows ρ := by
    induction a using mi_induction with
    | base => simpa [Function.comp_apply,valueRow,Extension.read_single] using h1 s
    | step a i ih =>
      have hd := (Extension.system L).closed i _ ih
      simpa [Extension.prolong_single,Universal.inc] using hd
  apply Submodule.eq_top_iff'.mpr
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | single t b => simpa [Finsupp.smul_single] using Submodule.smul_mem _ b (hc t.1 t.2)

theorem taylor_top (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) : Extension.systemRows (expand p) = ⊤ :=
  system_top (lift p) (unit_ideal hn hq ht)

lemma clear_rows (hf : Slice.Fractions p) {w : Extension.Rows n (coeffRing n K)}
    (hw : w ∈ Extension.systemRows (expand p)) :
    ∃ d v, p d ≠ 0 ∧ v ∈ equations row ∧
      ∀ t, p (v t) = p d * MvPowerSeries.constantCoeff (w t) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    refine ⟨1,v,by simp,Submodule.subset_span hv,fun t => ?_⟩
    rw [Extension.read_apply,expand,Slice.pull,Slice.base_const,map_one,one_mul]
  | zero => exact ⟨1,0,by simp,Submodule.zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,u,ha,hu,eu⟩ := hx
    obtain ⟨b,v,hb,hv,ev⟩ := hy
    refine ⟨a*b,b • u + a • v,by rw [map_mul]; exact mul_ne_zero ha hb,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv),fun t => ?_⟩
    simp only [add_apply,smul_apply,smul_eq_mul,map_add,map_mul,eu,ev]
    ring
  | smul a w _ ih =>
    obtain ⟨d,v,hd,hv,ev⟩ := ih
    obtain ⟨b,c,hb,hc⟩ := hf (MvPowerSeries.constantCoeff a)
    refine ⟨b*d,c • v,by rw [map_mul]; exact mul_ne_zero hb hd,Submodule.smul_mem _ _ hv,fun t => ?_⟩
    simp only [smul_apply,smul_eq_mul,map_mul,hc,ev]
    ring

variable {P : Ideal (Pol n q)}

theorem full_residue (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) :
    Top n q ≤ sat (residue P) hp := by
  obtain ⟨K,hK,p,rfl,hf⟩ := fraction_at P hp
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  intro w _
  have hw : Extension.readRow (expand p) w ∈ Extension.systemRows (expand p) := by
    rw [taylor_top hn hq ht]
    exact Submodule.mem_top
  obtain ⟨d,v,hd,hv,ev⟩ := clear_rows hf hw
  refine ⟨d,hd,Submodule.mem_sup.mpr ⟨v,hv,d • w - v,?_,add_sub_cancel _ _⟩⟩
  apply distribute
  intro s a
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [RingHom.mem_ker,sub_apply,smul_apply,smul_eq_mul,map_sub,map_mul,
    ev,Extension.read_apply,expand,Slice.pull,Slice.base_const,sub_self]

theorem powers_residue (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (k : ℕ) :
    Top n q ≤ sat (equations row ⊔ P ^ k • Top n q) hp := by
  induction k with
  | zero => simpa [Graded.Top] using le_sat (⊤ : Submodule (Pol n q) (Row n q)) hp
  | succ k ih =>
    rw [pow_succ',Submodule.mul_smul]
    exact (full_residue hn hq hp ht).trans (Local.restrict_span hp ih)

theorem escape_level (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (k : ℕ)
    {A B : Submodule (Pol n q) (Row n q)} (ha : A.FG) (hab : A ⊔ B = ⊤) :
    Top n q ≤ sat (equations row ⊔ P ^ k • B) hp := by
  apply Local.eliminate (J := A) hp ha le_top
  · apply (powers_residue hn hq hp ht k).trans
    apply Local.through
    refine le_trans ?_ (le_sat _ hp)
    unfold Graded.Top
    rw [← hab,Submodule.smul_sup,sup_comm (P ^ k • A)]
    exact sup_le (le_sup_left.trans le_sup_left)
      (sup_le (le_sup_right.trans le_sup_left) (Submodule.smul_le_right.trans le_sup_right))
  apply (full_residue hn hq hp ht).trans
  apply Local.through
  exact le_trans (sup_le_sup_right le_sup_left _) (le_sat _ hp)

def above (n q b : ℕ) : Submodule (Pol n q) (Row n q) where
  carrier := {w | ∀ s a, deg a ≤ b → w (s,a) = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro w v hw hv s a ha
    rw [add_apply,hw s a ha,hv s a ha,add_zero]
  smul_mem' := by
    intro c w hw s a ha
    rw [smul_apply,hw s a ha,smul_zero]

lemma split_level (n q b : ℕ) : level n q b ⊔ above n q b = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro w
  apply distribute
  intro s a
  apply Submodule.smul_mem
  by_cases ha : deg a ≤ b
  · exact Submodule.mem_sup_left (cell_mem s ha)
  apply Submodule.mem_sup_right
  intro t u hu
  have he : (s,a) ≠ (t,u) := fun h => ha (by rw [show a = u from congrArg Prod.snd h]; exact hu)
  exact Finsupp.single_eq_of_ne he.symm

theorem escape_orders (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (k b : ℕ) :
    Top n q ≤ sat (equations row ⊔ P ^ k • above n q b) hp :=
  escape_level hn hq hp ht k (level_fg n q b) (split_level n q b)

end Gromov.CurvedNonlinear.Characteristic
end
