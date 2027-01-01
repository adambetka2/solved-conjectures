module

public import Digitization.TermPrediction
public import Digitization.ConcreteShellSystem

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open MeasureTheory Finset
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open YMMassGap.QuantumRigidity.SUNPlaquetteComm
open Digitization.MultiLinkForm Digitization.AgmonWeight Digitization.OperatorLiebRobinson

namespace Digitization.ConcreteShellSystem

variable {N M P B : ℕ} [Fact (2 ≤ N)]

def groupLinks (supp : Fin P → Finset (Fin M)) (owner : Fin P → Fin M) (e : Fin M) :=
  insert e ((univ.filter fun p => owner p = e).biUnion supp)

def groupGraph (supp : Fin P → Finset (Fin M)) (owner : Fin P → Fin M) (e : Fin M) :=
  univ.filter fun f => ¬ Disjoint (groupLinks supp owner e) (groupLinks supp owner f)

def GalerkinLocality : Prop :=
  ∀ {N M P B : ℕ} [Fact (2 ≤ N)] {L : PlaquetteModel N M P} {g : ℝ}
    {sys : ShellSystem (MultiPolySpace N M B) M P}, PlaquetteGalerkin L g sys →
    ∃ owner : Fin P → Fin M, (∀ p, owner p ∈ sys.supp p) ∧
      (∀ e, (groupGraph sys.supp owner e).card ≤ (1 + 4 * sys.kMax) * (1 + sys.kMax)) ∧
      ∀ R : ℝ,
      let T := fun e => sys.T e + magneticGroup sys owner e
      let C := fun e => cappedKin sys e R + magneticGroup sys owner e
      ∀ e f, f ∉ groupGraph sys.supp owner e → Commute (T e) (C f) ∧ Commute (C e) (C f)

private abbrev Labels (N B : ℕ) [Fact (2 ≤ N)] (S : Finset (Fin M)) :=
  ↥S → Fin (polyDim N B)

private def patch (S : Finset (Fin M)) (a : Labels N B S)
    (b : Fin M → Fin (polyDim N B)) : Fin M → Fin (polyDim N B) :=
  fun i => if hi : i ∈ S then a ⟨i, hi⟩ else b i

private def ActsWithin (S : Finset (Fin M)) (A : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B) :=
  ∃ K : Labels N B S → Labels N B S → ℂ, ∀ v b,
    (A v).ofLp b = ∑ a, K (fun i => b i) a * v.ofLp (patch S a b)

private lemma ActsWithin.comm {S T : Finset (Fin M)}
    {A D : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B}
    (hA : ActsWithin S A) (hD : ActsWithin T D) (h : Disjoint S T) : Commute A D := by
  obtain ⟨K, hK⟩ := hA
  obtain ⟨J, hJ⟩ := hD
  change A * D = D * A
  ext v b
  change (A (D v)).ofLp b = (D (A v)).ofLp b
  rw [hK, hJ]
  simp_rw [hJ, hK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  have h1 : (fun i : ↥T => patch S a b i) = (fun i : ↥T => b i) := by
    funext i
    exact dite_eq_right (Finset.disjoint_left.mp h.symm i.property)
  have h2 : (fun i : ↥S => patch T c b i) = (fun i : ↥S => b i) := by
    funext i
    exact dite_eq_right (Finset.disjoint_left.mp h i.property)
  have h3 : patch T c (patch S a b) = patch S a (patch T c b) := by
    funext i
    by_cases hi : i ∈ S
    · simp [patch, hi, Finset.disjoint_left.mp h hi]
    · simp [patch, hi]
  rw [h1, h2, h3, mul_left_comm]

private lemma diagonal_local (S : Finset (Fin M))
    (A : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B)
    (d : Labels N B S → ℂ)
    (hA : ∀ v b, (A v).ofLp b = d (fun i => b i) * v.ofLp b) :
    ActsWithin S A := by
  refine ⟨fun b a => if b = a then d b else 0, fun v b => ?_⟩
  have he : patch S (fun i => b i) b = b := by
    funext i
    by_cases hi : i ∈ S <;> simp [patch, hi]
  simp [ite_mul, he, hA]

private lemma diagonal_terms {L : PlaquetteModel N M P} {g : ℝ}
    {sys : ShellSystem (MultiPolySpace N M B) M P} (hg : PlaquetteGalerkin L g sys)
    (e : Fin M) (R : ℝ) (S : Finset (Fin M)) (he : e ∈ S) :
    ActsWithin S (sys.T e) ∧ ActsWithin S (cappedKin sys e R) := by
  let k := fun i => (((g ^ 2 * polyEigVal N B i : ℝ) : ℂ))
  let high := fun i => R < sys.g * ((Nat.floor (Real.sqrt (polyEigVal N B i)) : ℝ) + 1)
  have hT (v : MultiPolySpace N M B) b : (sys.T e v).ofLp b = k (b e) * v.ofLp b := by
    rw [hg.kinetic]
    rfl
  have hQ (v : MultiPolySpace N M B) b :
      (excessProj sys e R v).ofLp b = if high (b e) then v.ofLp b else 0 := by
    have hs : multiShellOf b ∈ sys.shells := by
      rw [hg.shells]
      exact mem_image_of_mem _ (mem_univ _)
    have h := weighted_shell_apply
      (sys.shells.filter (fun j => R < sys.g * ((j e : ℝ) + 1))) (fun _ => 1) v b
    rw [excessProj, hg.projections]
    simp only [Complex.ofReal_one, one_smul, one_mul, mem_filter, hs, true_and] at h
    rw [h]
    by_cases hh : high (b e)
    · rw [ite_eq_left hh, ite_eq_left (show R < sys.g * ((multiShellOf b e : ℝ) + 1) from hh)]
    · rw [ite_eq_right hh, ite_eq_right (show ¬ R < sys.g * ((multiShellOf b e : ℝ) + 1) from hh)]
  refine ⟨diagonal_local S _ (fun b => k (b ⟨e, he⟩)) hT, ?_⟩
  classical
  refine diagonal_local S _ (fun b => if high (b ⟨e, he⟩) then (R ^ 2 : ℝ) else k (b ⟨e, he⟩)) ?_
  intro v b
  change (sys.T e (v - excessProj sys e R v)).ofLp b +
    ((R ^ 2 : ℝ) : ℂ) * (excessProj sys e R v).ofLp b = _
  rw [hT, hQ, PiLp.sub_apply, hQ]
  by_cases h : high (b e) <;> simp [h]

private def blockBasis {ι : Type} [Fintype ι] (b : ι → Fin (polyDim N B)) (x : ι → SUN N) :=
  ∏ i, (polyEigBasis N B (b i)).fn (x i)

private lemma basis_split (S : Finset (Fin M)) (b : Fin M → Fin (polyDim N B))
    (u : SubCfg N M S) (y : CompCfg N M S) :
    basisProd b (mergeCfg S u y) =
      blockBasis (fun i : ↥S => b i) u * blockBasis (fun i : {i // i ∉ S} => b i) y := by
  unfold basisProd blockBasis
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
  congr 1
  · apply prod_congr (by ext; simp)
    intro i _
    simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  · apply prod_congr (by ext; simp)
    intro i _
    simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

private def blockEntry (S : Finset (Fin M)) (W : Cfg N M → ℝ)
    (b a : Labels N B S) : ℂ :=
  ∫ u, (W (mergeCfg S u (fun _ => 1)) : ℂ) * star (blockBasis b u) * blockBasis a u
    ∂subHaar N M S

private lemma block_integral (S : Finset (Fin M)) (W : Cfg N M → ℝ) (hW : Continuous W)
    (hlocal : ∀ u y, W (mergeCfg S u y) = W (mergeCfg S u (fun _ => 1)))
    (b a : Fin M → Fin (polyDim N B)) :
    ∫ x, (W x : ℂ) * star (basisProd b x) * basisProd a x ∂cfgHaar N M =
      if (fun i : {i // i ∉ S} => b i) = (fun i : {i // i ∉ S} => a i) then
        blockEntry S W (fun i : ↥S => b i) (fun i : ↥S => a i) else 0 := by
  have hc : Continuous (fun x => (W x : ℂ) * star (basisProd b x) * basisProd a x) :=
    (((Complex.continuous_ofReal.comp hW).mul (continuous_basisProd b).star).mul
      (continuous_basisProd a))
  rw [integral_cfg_split S hc]
  have hsplit (u : SubCfg N M S) (y : CompCfg N M S) :
      (W (mergeCfg S u y) : ℂ) * star (basisProd b (mergeCfg S u y)) * basisProd a (mergeCfg S u y) =
        ((W (mergeCfg S u (fun _ => 1)) : ℂ) * star (blockBasis (fun i : ↥S => b i) u) *
          blockBasis (fun i : ↥S => a i) u) *
        (∏ i : {i // i ∉ S}, star ((polyEigBasis N B (b i)).fn (y i)) *
          (polyEigBasis N B (a i)).fn (y i)) := by
    rw [hlocal, basis_split, basis_split, star_mul, prod_mul_distrib]
    unfold blockBasis
    rw [star_prod, star_prod]
    ring
  simp_rw [hsplit, integral_const_mul]
  unfold compHaar
  have h := basis_pair_integral (fun i : {i // i ∉ S} => b i) (fun i : {i // i ∉ S} => a i)
  simp_rw [h]
  split <;> simp [*, blockEntry]

private lemma potential_local (S : Finset (Fin M)) (W : Cfg N M → ℝ) (hW : Continuous W)
    (hlocal : ∀ u y, W (mergeCfg S u y) = W (mergeCfg S u (fun _ => 1))) :
    ActsWithin S (multiPotOp (B := B) W hW) := by
  refine ⟨blockEntry S W, fun v b => ?_⟩
  let split := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : Fin M => Fin (polyDim N B))
  change ∫ x, (W x : ℂ) * star (basisProd b x) * evalMultiPoly v x ∂cfgHaar N M = _
  have hsum (x : Cfg N M) :
      (W x : ℂ) * star (basisProd b x) * evalMultiPoly v x =
        ∑ a, ((W x : ℂ) * star (basisProd b x) * basisProd a x) * v.ofLp a := by
    unfold evalMultiPoly
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp_rw [hsum]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const, block_integral S W hW hlocal]
    rw [← split.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr (by ext; simp) fun a _ => ?_
    have h1 (c : {i // i ∉ S} → Fin (polyDim N B)) :
        (fun i : {i // i ∉ S} => split.symm (a, c) i) = c := by
      exact congrArg Prod.snd (split.apply_symm_apply (a, c))
    have h2 (c : {i // i ∉ S} → Fin (polyDim N B)) :
        (fun i : ↥S => split.symm (a, c) i) = a := by
      exact congrArg Prod.fst (split.apply_symm_apply (a, c))
    have hp : split.symm (a, fun i => b i) = patch S a b := by
      funext i
      simp [split, Equiv.piEquivPiSubtypeProd_symm_apply, patch]
    simp [h1, h2, ite_mul, hp]
  · intro a _
    exact ((((Complex.continuous_ofReal.comp hW).mul (continuous_basisProd b).star).mul
      (continuous_basisProd a)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private lemma plaquette_local (p : Plaquette M) (S : Finset (Fin M))
    (h : plaquetteSupp p ⊆ S) :
    ActsWithin S (multiPotOp (N := N) (B := B) p.deficit p.continuous_deficit) := by
  refine potential_local _ _ _ fun u y => ?_
  have hi (j) : (p.links j).link ∈ S := h (mem_image_of_mem _ (mem_univ j))
  have he (j) : (p.links j).eval (mergeCfg S u y) =
      (p.links j).eval (mergeCfg S u (fun _ => 1)) := by
    simp [SignedLink.eval, mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  simp only [Plaquette.deficit, Plaquette.hol_eq, he]

private lemma graph_degree {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (sys : ShellSystem H M P) (owner : Fin P → Fin M)
    (ho : ∀ p, owner p ∈ sys.supp p) (e : Fin M) :
    (groupGraph sys.supp owner e).card ≤ (1 + 4 * sys.kMax) * (1 + sys.kMax) := by
  let owned := univ.filter fun p => owner p = e
  let incident := fun i => univ.filter fun p => i ∈ sys.supp p
  let groups := fun i => insert i ((incident i).image owner)
  have hc : owned.card ≤ sys.kMax := by
    refine le_trans (card_le_card ?_) (sys.hdeg e)
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2 ▸ ho p⟩
  have hs : (groupLinks sys.supp owner e).card ≤ 1 + 4 * sys.kMax := by
    refine (card_insert_le _ _).trans ?_
    have hb := card_biUnion_le_card_mul owned sys.supp 4 (fun p _ => sys.hsupp p)
    rw [add_comm 1, mul_comm 4]
    exact Nat.add_le_add_right (hb.trans (Nat.mul_le_mul_right 4 hc)) _
  have hg (i) : (groups i).card ≤ 1 + sys.kMax := by
    rw [add_comm]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (sys.hdeg i)) _)
  have hsub : groupGraph sys.supp owner e ⊆ (groupLinks sys.supp owner e).biUnion groups := by
    intro f hf
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hf).2
    refine mem_biUnion.mpr ⟨i, hi, ?_⟩
    rcases mem_insert.mp hi' with hif | hf'
    · exact mem_insert.mpr (.inl hif.symm)
    · obtain ⟨p, hp, hip⟩ := mem_biUnion.mp hf'
      exact mem_insert.mpr (.inr (mem_image.mpr
        ⟨p, mem_filter.mpr ⟨mem_univ _, hip⟩, (mem_filter.mp hp).2⟩))
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ groups _ fun i _ => hg i).trans
    (Nat.mul_le_mul_right _ hs))

private lemma comm_group {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (sys : ShellSystem H M P) (owner : Fin P → Fin M) (e : Fin M)
    (X : H →L[ℂ] H) (h : ∀ p ∈ univ.filter (fun p => owner p = e), Commute X (sys.V p)) :
    Commute X (magneticGroup sys owner e) := by
  let A := ∑ p ∈ univ.filter (fun p => owner p = e), sys.V p
  have hc : X * A = A * X := (Commute.sum_right _ _ _ h).eq
  change X * ((sys.g ^ 2)⁻¹ • A) = ((sys.g ^ 2)⁻¹ • A) * X
  ext v
  have hv : X (A v) = A (X v) := DFunLike.congr_fun hc v
  change X ((↑((sys.g ^ 2)⁻¹ : ℝ) : ℂ) • A v) = (↑((sys.g ^ 2)⁻¹ : ℝ) : ℂ) • A (X v)
  rw [map_smul, hv]

private lemma group_comm {L : PlaquetteModel N M P} {g : ℝ}
    {sys : ShellSystem (MultiPolySpace N M B) M P} (hg : PlaquetteGalerkin L g sys)
    (owner : Fin P → Fin M) (e f : Fin M)
    {A D : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B}
    (hA : ActsWithin (groupLinks sys.supp owner e) A)
    (hD : ActsWithin (groupLinks sys.supp owner f) D)
    (h : Disjoint (groupLinks sys.supp owner e) (groupLinks sys.supp owner f)) :
    Commute (A + magneticGroup sys owner e) (D + magneticGroup sys owner f) := by
  have hV (i) (p) (hp : p ∈ univ.filter fun p => owner p = i) :
      ActsWithin (groupLinks sys.supp owner i) (sys.V p) := by
    rw [hg.potentials]
    refine plaquette_local _ _ ?_
    intro j hj
    have hj' : j ∈ sys.supp p := by rw [hg.supports]; exact hj
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨p, hp, hj'⟩))
  have hr {X} (hx : ActsWithin (groupLinks sys.supp owner e) X) :
      Commute X (D + magneticGroup sys owner f) :=
    (hx.comm hD h).add_right (comm_group _ _ _ _ fun q hq => hx.comm (hV f q hq) h)
  exact (hr hA).add_left (comm_group _ _ _ _ fun p hp => (hr (hV e p hp)).symm).symm

theorem galerkin_locality : GalerkinLocality := by
  intro N M P B _ L g sys hg
  let owner := fun p => ((L.plaq p).links 0).link
  have ho (p) : owner p ∈ sys.supp p := by
    rw [hg.supports]
    exact mem_image_of_mem _ (mem_univ 0)
  refine ⟨owner, ho, graph_degree sys owner ho, ?_⟩
  intro R T C e f hf
  have hd : Disjoint (groupLinks sys.supp owner e) (groupLinks sys.supp owner f) := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _, h⟩)
  have localK (i) := diagonal_terms hg i R (groupLinks sys.supp owner i) (mem_insert_self _ _)
  exact ⟨group_comm hg owner e f (localK e).1 (localK f).2 hd,
    group_comm hg owner e f (localK e).2 (localK f).2 hd⟩

end Digitization.ConcreteShellSystem
