module

public import Digitization.MultiLinkForm
public import Digitization.AgmonWeight
public import Digitization.HardWall
public import Digitization.ChargedMatter
public import MassGap.QuantumRigidity.SUNHaarIntegration
public import MassGap.QuantumRigidity.SUNCasimir
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace
open MeasureTheory Set Finset Real Topology Filter Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open YMMassGap.QuantumRigidity.SUNPlaquetteComm
open Digitization.MultiLinkForm
open Digitization.AgmonWeight
open Digitization.ChargedMatter

namespace Digitization.ConcreteShellSystem

section MatrixPolyDensity

def entryContMap (N M : ℕ) (p : Fin M × Fin N × Fin N) : C(Cfg N M, ℂ) :=
  ⟨fun x => (x p.1).val p.2.1 p.2.2,
    ((continuous_apply p.2.2).comp ((continuous_apply p.2.1).comp
      (continuous_subtypeVal.comp (continuous_apply p.1))))⟩

def entryPolySubalgebra (N M : ℕ) : StarSubalgebra ℂ C(Cfg N M, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range (entryContMap N M))

theorem matrixPoly_dense_continuous (N M : ℕ) :
    (entryPolySubalgebra N M).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  have hex : ∃ e : Fin M, x e ≠ y e := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨e, he⟩ := hex
  have hmat : (x e).val ≠ (y e).val := fun h => he (Subtype.ext h)
  have hent : ∃ i j : Fin N, (x e).val i j ≠ (y e).val i j := by
    by_contra hall
    push Not at hall
    exact hmat (Matrix.ext fun i j => hall i j)
  obtain ⟨i, j, hij⟩ := hent
  refine ⟨entryContMap N M (e, i, j), ?_, hij⟩
  exact ⟨entryContMap N M (e, i, j),
    StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self (e, i, j)), rfl⟩

end MatrixPolyDensity

section SingleLinkPolynomialSpace

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cintU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SUN N → E} (hf : Continuous f) : Integrable f (sunHaar N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem sunHaar_left_ibp_complex (a : Axis N) {f f' g g' : SUN N → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g')
    (hdf : ∀ u : SUN N, HasDerivAt (fun t : ℝ => f (axisPath N a t * u)) (f' u) 0)
    (hdg : ∀ u : SUN N, HasDerivAt (fun t : ℝ => g (axisPath N a t * u)) (g' u) 0) :
    ∫ u : SUN N, star (f' u) * g u ∂sunHaar N =
      -∫ u : SUN N, star (f u) * g' u ∂sunHaar N := by
  have hstar_deriv (u : SUN N) :
      HasDerivAt (fun t : ℝ => star (f (axisPath N a t * u))) (star (f' u)) 0 := by
    have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdf u)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hprod_deriv (u : SUN N) :
      HasDerivAt (fun t : ℝ => star (f (axisPath N a t * u)) * g (axisPath N a t * u))
        (star (f' u) * g u + star (f u) * g' u) 0 := by
    have h := (hstar_deriv u).fun_mul (hdg u)
    simpa [axisPath_zero, one_mul] using h
  have hre : ∫ u : SUN N, (star (f' u) * g u + star (f u) * g' u).re ∂sunHaar N = 0 :=
    sunHaar_left_ibp a (Complex.continuous_re.comp (hf.star.mul hg))
      (Complex.continuous_re.comp ((hf'.star.mul hg).add (hf.star.mul hg')))
      (fun u => Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hprod_deriv u))
  have him : ∫ u : SUN N, (star (f' u) * g u + star (f u) * g' u).im ∂sunHaar N = 0 :=
    sunHaar_left_ibp a (Complex.continuous_im.comp (hf.star.mul hg))
      (Complex.continuous_im.comp ((hf'.star.mul hg).add (hf.star.mul hg')))
      (fun u => Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hprod_deriv u))
  have hi1 : Integrable (fun u : SUN N => star (f' u) * g u) (sunHaar N) := cintU (hf'.star.mul hg)
  have hi2 : Integrable (fun u : SUN N => star (f u) * g' u) (sunHaar N) := cintU (hf.star.mul hg')
  have hzero : ∫ u : SUN N, (star (f' u) * g u + star (f u) * g' u) ∂sunHaar N = 0 := by
    apply Complex.ext
    · have h := Complex.reCLM.integral_comp_comm (hi1.add hi2)
      simpa [Complex.reCLM_apply] using h.symm.trans hre
    · have h := Complex.imCLM.integral_comp_comm (hi1.add hi2)
      simpa [Complex.imCLM_apply] using h.symm.trans him
  rw [integral_add hi1 hi2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

abbrev GenIdx (N : ℕ) := Bool × Fin N × Fin N

def sunGen (N : ℕ) : GenIdx N → SUN N → ℂ
  | (false, i, j), u => u.val i j
  | (true, i, j), u => star (u.val i j)

theorem continuous_sunGen (g : GenIdx N) : Continuous (sunGen N g) := by
  rcases g with ⟨b, i, j⟩
  have h0 : Continuous (fun u : SUN N => u.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
  cases b
  · exact h0
  · exact h0.star

def sunGenDeriv (N : ℕ) (a : Axis N) : GenIdx N → SUN N → ℂ
  | (false, i, j), u => ∑ l : Fin N, (sunLieBasis N a).val i l * u.val l j
  | (true, i, j), u => ∑ l : Fin N, star ((sunLieBasis N a).val i l) * star (u.val l j)

theorem continuous_sunGenDeriv (a : Axis N) (g : GenIdx N) : Continuous (sunGenDeriv N a g) := by
  rcases g with ⟨b, i, j⟩
  cases b
  · exact continuous_finset_sum _ fun l _ => continuous_const.mul (continuous_sunGen (false, l, j))
  · exact continuous_finset_sum _ fun l _ => continuous_const.mul (continuous_sunGen (true, l, j))

private def matEntryCLM (N : ℕ) (i j : Fin N) : Mat N →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun r A => by simp [Matrix.smul_apply] }

theorem sunGen_hasDeriv (a : Axis N) (g : GenIdx N) (u : SUN N) :
    HasDerivAt (fun t : ℝ => sunGen N g (axisPath N a t * u)) (sunGenDeriv N a g u) 0 := by
  rcases g with ⟨b, i, j⟩
  have hmat : HasDerivAt (fun t : ℝ => (axisPath N a t * u).val)
      ((sunLieBasis N a).val * u.val) 0 :=
    (lieFlow_deriv_zero (sunLieBasis N a)).mul_const u.val
  have hent : HasDerivAt (fun t : ℝ => (axisPath N a t * u).val i j)
      (((sunLieBasis N a).val * u.val) i j) 0 :=
    (matEntryCLM N i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmat
  cases b
  · simpa [sunGen, sunGenDeriv, Matrix.mul_apply] using hent
  · have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hent
    refine (hconj.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp [sunGenDeriv, Matrix.mul_apply]

abbrev MonomialIdx (N B : ℕ) := Fin B → Option (GenIdx N)

def sunMonomial (N B : ℕ) (m : MonomialIdx N B) (u : SUN N) : ℂ :=
  ∏ k : Fin B, match m k with
    | none => 1
    | some g => sunGen N g u

theorem continuous_sunMonomial {B : ℕ} (m : MonomialIdx N B) : Continuous (sunMonomial N B m) :=
  continuous_finset_prod _ fun k _ => by
    cases hm : m k with
    | none => exact continuous_const
    | some g => exact continuous_sunGen g

def polySubmodule (N B : ℕ) : Submodule ℂ (SUN N → ℂ) :=
  Submodule.span ℂ (Set.range (sunMonomial N B))

theorem polySubmodule_finiteDimensional (N B : ℕ) :
    FiniteDimensional ℂ (polySubmodule N B) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range (sunMonomial N B))

theorem polySubmodule_continuous {B : ℕ} {f : SUN N → ℂ} (hf : f ∈ polySubmodule N B) :
    Continuous f := by
  refine Submodule.span_induction ?_ continuous_const (fun _ _ _ _ hx hy => hx.add hy)
    (fun c _ _ hx => continuous_const.mul hx) hf
  rintro _ ⟨m, rfl⟩
  exact continuous_sunMonomial m

theorem polySubmodule_mono {B : ℕ} : polySubmodule N B ≤ polySubmodule N (B + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  refine Submodule.subset_span ⟨Fin.snoc m none, ?_⟩
  funext u
  unfold sunMonomial
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_last, Fin.snoc_castSucc]

theorem polySubmodule_one_mem (B : ℕ) : (fun _ : SUN N => (1 : ℂ)) ∈ polySubmodule N B := by
  refine Submodule.subset_span ⟨fun _ => none, ?_⟩
  funext u; simp [sunMonomial]

theorem polySubmodule_mul_gen {B : ℕ} (g : GenIdx N) {f : SUN N → ℂ} (hf : f ∈ polySubmodule N B) :
    (fun u => sunGen N g u * f u) ∈ polySubmodule N (B + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, rfl⟩
    refine Submodule.subset_span ⟨Fin.snoc m (some g), ?_⟩
    funext u
    unfold sunMonomial
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
  · have hz : (fun u : SUN N => sunGen N g u * (0 : SUN N → ℂ) u) = 0 := by funext u; simp
    rw [hz]; exact (polySubmodule N (B + 1)).zero_mem
  · intro x y _ _ hx hy
    have hrew : (fun u => sunGen N g u * (x + y) u) =
        (fun u => sunGen N g u * x u) + (fun u => sunGen N g u * y u) := by
      funext u; simp [mul_add]
    rw [hrew]; exact (polySubmodule N (B + 1)).add_mem hx hy
  · intro c x _ hx
    have hrew : (fun u => sunGen N g u * (c • x) u) = c • (fun u => sunGen N g u * x u) := by
      funext u; simp; ring
    rw [hrew]; exact (polySubmodule N (B + 1)).smul_mem c hx

theorem polySubmodule_star_mem {B : ℕ} {f : SUN N → ℂ} (hf : f ∈ polySubmodule N B) :
    (fun u => star (f u)) ∈ polySubmodule N B := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, rfl⟩
    let flip : Option (GenIdx N) → Option (GenIdx N) :=
      Option.map fun g => (!g.1, g.2.1, g.2.2)
    refine Submodule.subset_span ⟨fun k => flip (m k), ?_⟩
    funext u
    unfold sunMonomial
    rw [star_prod]
    apply Finset.prod_congr rfl; intro k _
    cases hm : m k with
    | none => simp [flip, hm]
    | some g =>
      rcases g with ⟨b, i, j⟩
      cases b <;> simp [flip, sunGen, hm]
  · have hz : (fun u : SUN N => star ((0 : SUN N → ℂ) u)) = 0 := by funext u; simp
    rw [hz]; exact (polySubmodule N B).zero_mem
  · intro x y _ _ hx hy
    have hrew : (fun u => star ((x + y) u)) = (fun u => star (x u)) + (fun u => star (y u)) := by
      funext u; simp
    rw [hrew]; exact (polySubmodule N B).add_mem hx hy
  · intro c x _ hx
    have hrew : (fun u => star ((c • x) u)) = (star c) • (fun u => star (x u)) := by
      funext u; simp [star_mul, mul_comm]
    rw [hrew]; exact (polySubmodule N B).smul_mem (star c) hx

def sunAxisDeriv (a : Axis N) (f : SUN N → ℂ) (u : SUN N) : ℂ :=
  deriv (fun t : ℝ => f (axisPath N a t * u)) 0

private theorem hasDerivAt_finset_prod_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k) 0) :
    HasDerivAt (fun t : ℝ => ∏ k ∈ s, f k t)
      (∑ k ∈ s, f' k * ∏ j ∈ s.erase k, f j 0) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hmul := hfa.fun_mul hfs
    have heq_f : (fun t : ℝ => ∏ k ∈ insert a s, f k t) = fun t => f a t * ∏ k ∈ s, f k t := by
      funext t; exact Finset.prod_insert ha
    rw [heq_f]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k hk
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
    ring

theorem polySubmodule_hasDeriv_and_mem {B : ℕ} (a : Axis N) {f : SUN N → ℂ}
    (hf : f ∈ polySubmodule N B) :
    (∀ u : SUN N, HasDerivAt (fun t : ℝ => f (axisPath N a t * u)) (sunAxisDeriv a f u) 0) ∧
    sunAxisDeriv a f ∈ polySubmodule N B := by
  suffices h : ∃ g ∈ polySubmodule N B,
      ∀ u : SUN N, HasDerivAt (fun t : ℝ => f (axisPath N a t * u)) (g u) 0 by
    obtain ⟨g, hg_mem, hg_deriv⟩ := h
    have heq : sunAxisDeriv a f = g := funext fun u => (hg_deriv u).deriv
    rw [heq]; exact ⟨hg_deriv, hg_mem⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, rfl⟩
    let factor : Fin B → SUN N → ℂ := fun k u =>
      match m k with | none => 1 | some g => sunGen N g u
    let dfactor : Fin B → SUN N → ℂ := fun k u =>
      match m k with | none => 0 | some g => sunGenDeriv N a g u
    let g : SUN N → ℂ := fun u =>
      ∑ k : Fin B, dfactor k u * ∏ j ∈ Finset.univ.erase k, factor j u
    refine ⟨g, ?_, fun u => ?_⟩
    · have hg_eq : g = ∑ k : Fin B, (fun u : SUN N =>
          dfactor k u * ∏ j ∈ Finset.univ.erase k, factor j u) := by
        funext u; simp [g]
      rw [hg_eq]
      refine Submodule.sum_mem _ fun k _ => ?_
      cases hmk : m k with
      | none =>
        have hz : (fun u => dfactor k u * ∏ j ∈ Finset.univ.erase k, factor j u) = 0 := by
          funext u; simp [dfactor, hmk]
        rw [hz]; exact (polySubmodule N B).zero_mem
      | some idx =>
        rcases idx with ⟨b, i, j⟩
        cases b
        · have hrew : (fun u => dfactor k u * ∏ r ∈ Finset.univ.erase k, factor r u) =
              ∑ l : Fin N, ((sunLieBasis N a).val i l) •
                sunMonomial N B (Function.update m k (some (false, l, j))) := by
            funext u
            simp only [dfactor, hmk, sunGenDeriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            apply Finset.sum_congr rfl; intro l _
            unfold sunMonomial
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
            have hrest : ∏ r ∈ Finset.univ.erase k,
                (match Function.update m k (some (false, l, j)) r with
                  | none => 1 | some g => sunGen N g u) =
                ∏ r ∈ Finset.univ.erase k, factor r u := by
              apply Finset.prod_congr rfl; intro r hr
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
            rw [hrest]; simp [sunGen, mul_assoc]
          rw [hrew]
          exact Submodule.sum_mem _ fun l _ =>
            (polySubmodule N B).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        · have hrew : (fun u => dfactor k u * ∏ r ∈ Finset.univ.erase k, factor r u) =
              ∑ l : Fin N, (star ((sunLieBasis N a).val i l)) •
                sunMonomial N B (Function.update m k (some (true, l, j))) := by
            funext u
            simp only [dfactor, hmk, sunGenDeriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            apply Finset.sum_congr rfl; intro l _
            unfold sunMonomial
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
            have hrest : ∏ r ∈ Finset.univ.erase k,
                (match Function.update m k (some (true, l, j)) r with
                  | none => 1 | some g => sunGen N g u) =
                ∏ r ∈ Finset.univ.erase k, factor r u := by
              apply Finset.prod_congr rfl; intro r hr
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
            rw [hrest]; simp [sunGen, mul_assoc]
          rw [hrew]
          exact Submodule.sum_mem _ fun l _ =>
            (polySubmodule N B).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    · have hprod := hasDerivAt_finset_prod_zero Finset.univ
        (fun k (t : ℝ) => factor k (axisPath N a t * u))
        (fun k => dfactor k u) (fun k _ => by
          cases hmk : m k with
          | none => simpa [factor, dfactor, hmk] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
          | some idx => simpa [factor, dfactor, hmk] using sunGen_hasDeriv a idx u)
      simpa [sunMonomial, g, factor, axisPath_zero, one_mul] using hprod
  · exact ⟨0, (polySubmodule N B).zero_mem, fun _ => hasDerivAt_const _ _⟩
  · rintro x y _ _ ⟨gx, hgx, hdx⟩ ⟨gy, hgy, hdy⟩
    exact ⟨gx + gy, (polySubmodule N B).add_mem hgx hgy, fun u => (hdx u).add (hdy u)⟩
  · rintro c x _ ⟨gx, hgx, hdx⟩
    exact ⟨c • gx, (polySubmodule N B).smul_mem c hgx, fun u => (hdx u).const_mul c⟩

theorem sunAxisDeriv_mul {B1 B2 : ℕ} (a : Axis N) {f g : SUN N → ℂ}
    (hf : f ∈ polySubmodule N B1) (hg : g ∈ polySubmodule N B2) (u : SUN N) :
    sunAxisDeriv a (fun v => f v * g v) u =
      sunAxisDeriv a f u * g u + f u * sunAxisDeriv a g u := by
  have hd := ((polySubmodule_hasDeriv_and_mem a hf).1 u).fun_mul
    ((polySubmodule_hasDeriv_and_mem a hg).1 u)
  simpa [sunAxisDeriv, axisPath_zero, one_mul] using hd.deriv

theorem sunAxisDeriv_add {B : ℕ} (a : Axis N) {f g : SUN N → ℂ}
    (hf : f ∈ polySubmodule N B) (hg : g ∈ polySubmodule N B) (u : SUN N) :
    sunAxisDeriv a (f + g) u = sunAxisDeriv a f u + sunAxisDeriv a g u :=
  (((polySubmodule_hasDeriv_and_mem a hf).1 u).add ((polySubmodule_hasDeriv_and_mem a hg).1 u)).deriv

theorem sunAxisDeriv_smul {B : ℕ} (a : Axis N) (c : ℂ) {f : SUN N → ℂ}
    (hf : f ∈ polySubmodule N B) (u : SUN N) :
    sunAxisDeriv a (c • f) u = c * sunAxisDeriv a f u :=
  (((polySubmodule_hasDeriv_and_mem a hf).1 u).const_mul c).deriv

theorem sunAxisDeriv_star {B : ℕ} (a : Axis N) {f : SUN N → ℂ}
    (hf : f ∈ polySubmodule N B) (u : SUN N) :
    sunAxisDeriv a (fun v => star (f v)) u = star (sunAxisDeriv a f u) := by
  have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((polySubmodule_hasDeriv_and_mem a hf).1 u)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)
  exact h.deriv

def structConst (N : ℕ) (a b c : Axis N) : ℝ :=
  (((sunLieBasis N c).val) * ((sunLieBasis N a).val * (sunLieBasis N b).val -
    (sunLieBasis N b).val * (sunLieBasis N a).val)).trace.re

theorem structConst_swap13 (a b c : Axis N) :
    structConst N c b a = -structConst N a b c := by
  unfold structConst
  let A := (sunLieBasis N a).val
  let B := (sunLieBasis N b).val
  let C := (sunLieBasis N c).val
  have h1 : (A * (C * B - B * C)).trace = -(C * (A * B - B * A)).trace := by
    have htr1 : (A * (C * B)).trace = (C * (B * A)).trace := by
      rw [Matrix.trace_mul_comm A (C * B), mul_assoc C B A]
    have htr2 : (A * (B * C)).trace = (C * (A * B)).trace := by
      rw [← mul_assoc A B C, Matrix.trace_mul_comm (A * B) C]
    rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, htr1, htr2]
    ring
  change (A * (C * B - B * C)).trace.re = -(C * (A * B - B * A)).trace.re
  rw [h1, Complex.neg_re]

theorem lieBracket_eq_sum (a b : Axis N) :
    (sunLieBasis N b).val * (sunLieBasis N a).val - (sunLieBasis N a).val * (sunLieBasis N b).val =
      ∑ c : Axis N, (structConst N a b c : ℂ) • (sunLieBasis N c).val := by
  let A := (sunLieBasis N a).val
  let B := (sunLieBasis N b).val
  have hmem : B * A - A * B ∈ sunLieAlgebra N := by
    refine ⟨?_, ?_⟩
    · dsimp only [A, B]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        lie_skew, lie_skew]
      simp [neg_mul, mul_neg]
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]
  let Z : sunLieAlgebra N := ⟨B * A - A * B, hmem⟩
  have hrepr := congrArg Subtype.val ((sunLieBasis N).sum_repr' Z)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hrepr
  change Z.val = _
  rw [← hrepr]
  apply Finset.sum_congr rfl; intro c _
  have hcoef : inner ℝ (sunLieBasis N c) Z = structConst N a b c := by
    change (((sunLieBasis N c).val)ᴴ * (B * A - A * B)).trace.re = _
    rw [lie_skew, neg_mul, Matrix.trace_neg, Complex.neg_re]
    unfold structConst
    have hsub : (sunLieBasis N c).val * (B * A - A * B) =
        -((sunLieBasis N c).val * (A * B - B * A)) := by rw [mul_sub, mul_sub]; abel
    rw [hsub, Matrix.trace_neg, Complex.neg_re, neg_neg]
  rw [hcoef]; ext i j; rfl

theorem sunAxisDeriv_comm {B : ℕ} (a b : Axis N) {f : SUN N → ℂ} (hf : f ∈ polySubmodule N B)
    (u : SUN N) :
    sunAxisDeriv a (sunAxisDeriv b f) u - sunAxisDeriv b (sunAxisDeriv a f) u =
      ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c f u := by
  have hgen_mem (g' : GenIdx N) : sunGen N g' ∈ polySubmodule N 1 := by
    refine Submodule.subset_span ⟨fun _ => some g', ?_⟩
    funext w; simp [sunMonomial]
  have h1 (x y : Axis N) (i j : Fin N) (v : SUN N) :
      sunAxisDeriv x (sunAxisDeriv y (sunGen N (false, i, j))) v =
        (((sunLieBasis N y).val * (sunLieBasis N x).val) * v.val) i j := by
    have hy : sunAxisDeriv y (sunGen N (false, i, j)) = sunGenDeriv N y (false, i, j) :=
      funext fun w => (sunGen_hasDeriv y (false, i, j) w).deriv
    rw [hy]
    have hd : HasDerivAt (fun t : ℝ => sunGenDeriv N y (false, i, j) (axisPath N x t * v))
        (∑ l : Fin N, (sunLieBasis N y).val i l * sunGenDeriv N x (false, l, j) v) 0 := by
      have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
        (A := fun l (t : ℝ) => (sunLieBasis N y).val i l * (axisPath N x t * v).val l j)
        (A' := fun l => (sunLieBasis N y).val i l * sunGenDeriv N x (false, l, j) v) (x := (0 : ℝ))
        (fun l _ => (sunGen_hasDeriv x (false, l, j) v).const_mul _)
      exact hs
    rw [sunAxisDeriv, hd.deriv]
    simp only [sunGenDeriv, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro l _; ring
  have hgen_false (i j : Fin N) (v : SUN N) :
      sunAxisDeriv a (sunAxisDeriv b (sunGen N (false, i, j))) v -
        sunAxisDeriv b (sunAxisDeriv a (sunGen N (false, i, j))) v =
        ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c (sunGen N (false, i, j)) v := by
    rw [h1 a b i j v, h1 b a i j v]
    have hlhs : (((sunLieBasis N b).val * (sunLieBasis N a).val) * v.val) i j -
        (((sunLieBasis N a).val * (sunLieBasis N b).val) * v.val) i j =
        (((sunLieBasis N b).val * (sunLieBasis N a).val -
          (sunLieBasis N a).val * (sunLieBasis N b).val) * v.val) i j := by
      rw [sub_mul]; rfl
    rw [hlhs, lieBracket_eq_sum a b, Finset.sum_mul, Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro c _
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hc : sunAxisDeriv c (sunGen N (false, i, j)) v = sunGenDeriv N c (false, i, j) v :=
      (sunGen_hasDeriv c (false, i, j) v).deriv
    rw [hc, sunGenDeriv, Matrix.mul_apply]
  have hgen : ∀ g : GenIdx N, ∀ v : SUN N,
      sunAxisDeriv a (sunAxisDeriv b (sunGen N g)) v -
        sunAxisDeriv b (sunAxisDeriv a (sunGen N g)) v =
        ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c (sunGen N g) v := by
    intro g v
    rcases g with ⟨flag, i, j⟩
    cases flag
    · exact hgen_false i j v
    · have hbase := hgen_false i j v
      have hstar_comm (x y : Axis N) :
          sunAxisDeriv x (sunAxisDeriv y (sunGen N (true, i, j))) v =
            star (sunAxisDeriv x (sunAxisDeriv y (sunGen N (false, i, j))) v) := by
        have hEq1 : sunAxisDeriv y (sunGen N (true, i, j)) =
            fun w => star (sunAxisDeriv y (sunGen N (false, i, j)) w) := by
          funext w
          exact sunAxisDeriv_star y (hgen_mem (false, i, j)) w
        rw [hEq1]
        exact sunAxisDeriv_star x (polySubmodule_hasDeriv_and_mem y (hgen_mem (false, i, j))).2 v
      rw [hstar_comm a b, hstar_comm b a, ← star_sub, hbase, star_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal]
      congr 1
      exact (sunAxisDeriv_star c (hgen_mem (false, i, j)) v).symm
  revert u
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, rfl⟩
    have hprod_comm : ∀ (S : Finset (Fin B)) (v : SUN N),
        let F : SUN N → ℂ := fun w => ∏ k ∈ S, match m k with | none => 1 | some g => sunGen N g w
        F ∈ polySubmodule N B ∧
        sunAxisDeriv a (sunAxisDeriv b F) v - sunAxisDeriv b (sunAxisDeriv a F) v =
          ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c F v := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro v
        refine ⟨polySubmodule_one_mem B, ?_⟩
        have h0 (x : Axis N) : sunAxisDeriv x (fun _ => (1 : ℂ)) = fun _ => 0 :=
          funext fun w => (hasDerivAt_const (0 : ℝ) (1 : ℂ)).deriv
        have h00 (x : Axis N) : sunAxisDeriv x (fun _ => (0 : ℂ)) = fun _ => 0 :=
          funext fun w => (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
        simp [h0, h00]
      | insert k s hk ih =>
        intro v
        let fac : SUN N → ℂ := fun w => match m k with | none => 1 | some g => sunGen N g w
        let rest : SUN N → ℂ := fun w => ∏ j ∈ s, match m j with | none => 1 | some g => sunGen N g w
        have hfac_mem : fac ∈ polySubmodule N 1 := by
          cases hmk : m k with
          | none => simpa [fac, hmk] using polySubmodule_one_mem 1
          | some g =>
            refine Submodule.subset_span ⟨fun _ => some g, ?_⟩
            funext w; simp [fac, hmk, sunMonomial]
        have hrest_mem : rest ∈ polySubmodule N B := (ih v).1
        have hF_eq : (fun w => ∏ j ∈ insert k s, match m j with | none => 1 | some g => sunGen N g w) =
            fun w => fac w * rest w := by
          funext w; exact Finset.prod_insert hk
        have hF_mem : (fun w => fac w * rest w) ∈ polySubmodule N B := by
          let m' : MonomialIdx N B := fun j => if j ∈ insert k s then m j else none
          refine Submodule.subset_span ⟨m', ?_⟩
          funext w
          rw [← congrFun hF_eq w]
          unfold sunMonomial
          symm
          rw [← Finset.prod_subset (Finset.subset_univ (insert k s))]
          · apply Finset.prod_congr rfl; intro j hj; dsimp only [m']; simp [hj]
          · intro j _ hj; dsimp only [m']; simp [hj]
        refine ⟨hF_eq ▸ hF_mem, ?_⟩
        rw [hF_eq]
        have hdb : sunAxisDeriv b (fun w => fac w * rest w) =
            fun w => sunAxisDeriv b fac w * rest w + fac w * sunAxisDeriv b rest w :=
          funext fun w => sunAxisDeriv_mul b hfac_mem hrest_mem w
        have hda : sunAxisDeriv a (fun w => fac w * rest w) =
            fun w => sunAxisDeriv a fac w * rest w + fac w * sunAxisDeriv a rest w :=
          funext fun w => sunAxisDeriv_mul a hfac_mem hrest_mem w
        have hfab_mem : sunAxisDeriv b fac ∈ polySubmodule N 1 :=
          (polySubmodule_hasDeriv_and_mem b hfac_mem).2
        have hfaa_mem : sunAxisDeriv a fac ∈ polySubmodule N 1 :=
          (polySubmodule_hasDeriv_and_mem a hfac_mem).2
        have hrab_mem : sunAxisDeriv b rest ∈ polySubmodule N B :=
          (polySubmodule_hasDeriv_and_mem b hrest_mem).2
        have hraa_mem : sunAxisDeriv a rest ∈ polySubmodule N B :=
          (polySubmodule_hasDeriv_and_mem a hrest_mem).2
        have hmul_mem {p q : SUN N → ℂ} (hp : p ∈ polySubmodule N 1) (hq : q ∈ polySubmodule N B) :
            (fun w => p w * q w) ∈ polySubmodule N (B + 1) := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
          · rintro _ ⟨m1, rfl⟩
            cases hm0 : m1 0 with
            | none =>
              have h1 : (fun w => sunMonomial N 1 m1 w * q w) = q := by
                funext w; simp [sunMonomial, hm0]
              rw [h1]; exact polySubmodule_mono hq
            | some g =>
              have h1 : (fun w => sunMonomial N 1 m1 w * q w) = fun w => sunGen N g w * q w := by
                funext w; simp [sunMonomial, hm0]
              rw [h1]; exact polySubmodule_mul_gen g hq
          · have hz : (fun w : SUN N => (0 : SUN N → ℂ) w * q w) = 0 := by funext w; simp
            rw [hz]; exact (polySubmodule N (B + 1)).zero_mem
          · intro x y _ _ hx hy
            have hrew : (fun w => (x + y) w * q w) = (fun w => x w * q w) + (fun w => y w * q w) := by
              funext w; simp [add_mul]
            rw [hrew]; exact (polySubmodule N (B + 1)).add_mem hx hy
          · intro c x _ hx
            have hrew : (fun w => (c • x) w * q w) = c • (fun w => x w * q w) := by
              funext w; simp; ring
            rw [hrew]; exact (polySubmodule N (B + 1)).smul_mem c hx
        rw [hdb, hda]
        have hdab : sunAxisDeriv a (fun w => sunAxisDeriv b fac w * rest w + fac w * sunAxisDeriv b rest w) v =
            (sunAxisDeriv a (sunAxisDeriv b fac) v * rest v + sunAxisDeriv b fac v * sunAxisDeriv a rest v) +
            (sunAxisDeriv a fac v * sunAxisDeriv b rest v + fac v * sunAxisDeriv a (sunAxisDeriv b rest) v) := by
          have hadd := sunAxisDeriv_add a (hmul_mem hfab_mem hrest_mem) (hmul_mem hfac_mem hrab_mem) v
          rw [sunAxisDeriv_mul a hfab_mem hrest_mem v, sunAxisDeriv_mul a hfac_mem hrab_mem v] at hadd
          exact hadd
        have hdba : sunAxisDeriv b (fun w => sunAxisDeriv a fac w * rest w + fac w * sunAxisDeriv a rest w) v =
            (sunAxisDeriv b (sunAxisDeriv a fac) v * rest v + sunAxisDeriv a fac v * sunAxisDeriv b rest v) +
            (sunAxisDeriv b fac v * sunAxisDeriv a rest v + fac v * sunAxisDeriv b (sunAxisDeriv a rest) v) := by
          have hadd := sunAxisDeriv_add b (hmul_mem hfaa_mem hrest_mem) (hmul_mem hfac_mem hraa_mem) v
          rw [sunAxisDeriv_mul b hfaa_mem hrest_mem v, sunAxisDeriv_mul b hfac_mem hraa_mem v] at hadd
          exact hadd
        rw [hdab, hdba]
        have hfac_comm : sunAxisDeriv a (sunAxisDeriv b fac) v - sunAxisDeriv b (sunAxisDeriv a fac) v =
            ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c fac v := by
          cases hmk : m k with
          | none =>
            have h0 (x : Axis N) : sunAxisDeriv x (fun _ => (1 : ℂ)) = fun _ => 0 :=
              funext fun w => (hasDerivAt_const (0 : ℝ) (1 : ℂ)).deriv
            have h00 (x : Axis N) : sunAxisDeriv x (fun _ => (0 : ℂ)) = fun _ => 0 :=
              funext fun w => (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
            simp [fac, hmk, h0, h00]
          | some g => simpa [fac, hmk] using hgen g v
        have hrest_comm := (ih v).2
        have hmul_c (c : Axis N) : sunAxisDeriv c (fun w => fac w * rest w) v =
            sunAxisDeriv c fac v * rest v + fac v * sunAxisDeriv c rest v :=
          sunAxisDeriv_mul c hfac_mem hrest_mem v
        simp_rw [hmul_c, mul_add, Finset.sum_add_distrib]
        have hs1 : ∑ c : Axis N, (structConst N a b c : ℂ) * (sunAxisDeriv c fac v * rest v) =
            (∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c fac v) * rest v := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _; ring
        have hs2 : ∑ c : Axis N, (structConst N a b c : ℂ) * (fac v * sunAxisDeriv c rest v) =
            fac v * (∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c rest v) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
        rw [hs1, hs2, ← hfac_comm, ← hrest_comm]
        ring
    intro u
    exact (hprod_comm Finset.univ u).2
  · intro u
    have h0 (x : Axis N) : sunAxisDeriv x (0 : SUN N → ℂ) = 0 :=
      funext fun w => (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
    simp [h0]
  · intro x y hx hy ihx ihy u
    have hbx : sunAxisDeriv b (x + y) = sunAxisDeriv b x + sunAxisDeriv b y :=
      funext fun w => sunAxisDeriv_add b hx hy w
    have hax : sunAxisDeriv a (x + y) = sunAxisDeriv a x + sunAxisDeriv a y :=
      funext fun w => sunAxisDeriv_add a hx hy w
    rw [hbx, hax,
      sunAxisDeriv_add a (polySubmodule_hasDeriv_and_mem b hx).2 (polySubmodule_hasDeriv_and_mem b hy).2 u,
      sunAxisDeriv_add b (polySubmodule_hasDeriv_and_mem a hx).2 (polySubmodule_hasDeriv_and_mem a hy).2 u]
    have hsum : ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c (x + y) u =
        (∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c x u) +
        (∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c y u) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      rw [sunAxisDeriv_add c hx hy u]; ring
    rw [hsum, ← ihx u, ← ihy u]; ring
  · intro c x hx ihx u
    have hbx : sunAxisDeriv b (c • x) = c • sunAxisDeriv b x :=
      funext fun w => sunAxisDeriv_smul b c hx w
    have hax : sunAxisDeriv a (c • x) = c • sunAxisDeriv a x :=
      funext fun w => sunAxisDeriv_smul a c hx w
    rw [hbx, hax,
      sunAxisDeriv_smul a c (polySubmodule_hasDeriv_and_mem b hx).2 u,
      sunAxisDeriv_smul b c (polySubmodule_hasDeriv_and_mem a hx).2 u]
    have hsum : ∑ d : Axis N, (structConst N a b d : ℂ) * sunAxisDeriv d (c • x) u =
        c * ∑ d : Axis N, (structConst N a b d : ℂ) * sunAxisDeriv d x u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      rw [sunAxisDeriv_smul d c hx u]; ring
    rw [hsum, ← ihx u]; ring

structure PolySpace (N B : ℕ) where
  fn : SUN N → ℂ
  mem : fn ∈ polySubmodule N B

attribute [ext] PolySpace

instance (B : ℕ) : AddCommGroup (PolySpace N B) where
  add f g := ⟨f.fn + g.fn, (polySubmodule N B).add_mem f.mem g.mem⟩
  zero := ⟨0, (polySubmodule N B).zero_mem⟩
  neg f := ⟨-f.fn, (polySubmodule N B).neg_mem f.mem⟩
  sub f g := ⟨f.fn - g.fn, (polySubmodule N B).sub_mem f.mem g.mem⟩
  nsmul n f := ⟨(n : ℂ) • f.fn, (polySubmodule N B).smul_mem (n : ℂ) f.mem⟩
  zsmul z f := ⟨(z : ℂ) • f.fn, (polySubmodule N B).smul_mem (z : ℂ) f.mem⟩
  add_assoc _ _ _ := by ext u; exact add_assoc _ _ _
  zero_add _ := by ext u; exact zero_add _
  add_zero _ := by ext u; exact add_zero _
  neg_add_cancel _ := by ext u; exact neg_add_cancel _
  add_comm _ _ := by ext u; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext u; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext u; change ((0 : ℕ) : ℂ) * _ = 0; simp
  nsmul_succ n f := by ext u; change (((n + 1 : ℕ) : ℂ) * f.fn u) = (n : ℂ) * f.fn u + f.fn u; push_cast; ring
  zsmul_zero' _ := by ext u; change ((0 : ℤ) : ℂ) * _ = 0; simp
  zsmul_succ' n f := by ext u; change (((n.succ : ℤ) : ℂ) * f.fn u) = (n : ℂ) * f.fn u + f.fn u; push_cast; ring
  zsmul_neg' n f := by ext u; change (((Int.negSucc n : ℤ) : ℂ) * f.fn u) = -(((n.succ : ℤ) : ℂ) * f.fn u); push_cast; ring

instance (B : ℕ) : Module ℂ (PolySpace N B) where
  smul c f := ⟨c • f.fn, (polySubmodule N B).smul_mem c f.mem⟩
  one_smul f := by ext u; change (1 : ℂ) * f.fn u = f.fn u; exact one_mul _
  mul_smul c d f := by ext u; change (c * d) * f.fn u = c * (d * f.fn u); exact mul_assoc _ _ _
  smul_zero c := by ext u; change c * 0 = 0; exact mul_zero _
  smul_add c f g := by ext u; change c * (f.fn u + g.fn u) = c * f.fn u + c * g.fn u; exact mul_add _ _ _
  add_smul c d f := by ext u; change (c + d) * f.fn u = c * f.fn u + d * f.fn u; exact add_mul _ _ _
  zero_smul f := by ext u; change (0 : ℂ) * f.fn u = 0; exact zero_mul _

def polySpaceEquiv (N B : ℕ) [Fact (2 ≤ N)] : PolySpace N B ≃ₗ[ℂ] polySubmodule N B where
  toFun f := ⟨f.fn, f.mem⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (B : ℕ) : FiniteDimensional ℂ (PolySpace N B) :=
  letI := polySubmodule_finiteDimensional N B
  (polySpaceEquiv N B).symm.finiteDimensional

private theorem sunHaar_eq_zero_of_integral_norm_sq_eq_zero {f : SUN N → ℂ} (hf : Continuous f)
    (h0 : ∫ u : SUN N, ‖f u‖ ^ 2 ∂sunHaar N = 0) : ∀ u : SUN N, f u = 0 := by
  intro u
  by_contra hne
  have hpos : 0 < ‖f u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let U : Set (SUN N) := {v | ‖f u‖ ^ 2 / 2 < ‖f v‖ ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (hf.norm.pow 2)
  have hU_ne : U.Nonempty := ⟨u, by dsimp [U]; linarith⟩
  have hU_pos : 0 < sunHaar N U := hU_open.measure_pos (sunHaar N) hU_ne
  have hU_real : 0 < (sunHaar N).real U := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  have hlb : (‖f u‖ ^ 2 / 2) * (sunHaar N).real U ≤ ∫ v : SUN N, ‖f v‖ ^ 2 ∂sunHaar N := by
    have hmono := integral_mono ((integrable_const (‖f u‖ ^ 2 / 2)).indicator hU_open.measurableSet)
      (cintU (hf.norm.pow 2)) (fun v => by
        by_cases hv : v ∈ U
        · rw [Set.indicator_of_mem hv]; exact le_of_lt hv
        · rw [Set.indicator_of_notMem hv]; exact sq_nonneg _)
    rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hprod : 0 < (‖f u‖ ^ 2 / 2) * (sunHaar N).real U := by positivity
  linarith

@[instance_reducible]
def polyInnerCore (N B : ℕ) [Fact (2 ≤ N)] : InnerProductSpace.Core ℂ (PolySpace N B) where
  inner f g := ∫ u : SUN N, star (f.fn u) * g.fn u ∂sunHaar N
  conj_inner_symm f g := by
    change star (∫ u : SUN N, star (g.fn u) * f.fn u ∂sunHaar N) = _
    have h := Complex.conjCLE.integral_comp_comm (μ := sunHaar N)
      (fun u : SUN N => star (g.fn u) * f.fn u)
    simp only [Complex.conjCLE_apply, ← Complex.star_def] at h
    rw [← h]
    congr 1; funext u; rw [star_mul, star_star]
  re_inner_nonneg f := by
    have hc : Integrable (fun u : SUN N => star (f.fn u) * f.fn u) (sunHaar N) :=
      cintU ((polySubmodule_continuous f.mem).star.mul (polySubmodule_continuous f.mem))
    have h := Complex.reCLM.integral_comp_comm hc
    change (Complex.reCLM (∫ u : SUN N, star (f.fn u) * f.fn u ∂sunHaar N)) ≥ 0
    rw [← h]
    refine integral_nonneg fun u => ?_
    simp only [Complex.reCLM_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  add_left f g h := by
    have hrew : (fun u : SUN N => star (f.fn u + g.fn u) * h.fn u) =
        fun u => star (f.fn u) * h.fn u + star (g.fn u) * h.fn u := by
      funext u; simp [add_mul]
    change ∫ u : SUN N, star (f.fn u + g.fn u) * h.fn u ∂sunHaar N = _
    rw [hrew]
    exact integral_add
      (cintU ((polySubmodule_continuous f.mem).star.mul (polySubmodule_continuous h.mem)))
      (cintU ((polySubmodule_continuous g.mem).star.mul (polySubmodule_continuous h.mem)))
  smul_left f g c := by
    change ∫ u : SUN N, star (c * f.fn u) * g.fn u ∂sunHaar N = star c * _
    have hrew : (fun u : SUN N => star (c * f.fn u) * g.fn u) =
        fun u => star c * (star (f.fn u) * g.fn u) := by
      funext u; rw [star_mul]; ring
    rw [hrew, integral_const_mul]
  definite f hf := by
    have hc : Integrable (fun u : SUN N => star (f.fn u) * f.fn u) (sunHaar N) :=
      cintU ((polySubmodule_continuous f.mem).star.mul (polySubmodule_continuous f.mem))
    have hre := congrArg Complex.re hf
    change Complex.reCLM (∫ u : SUN N, star (f.fn u) * f.fn u ∂sunHaar N) = 0 at hre
    rw [← Complex.reCLM.integral_comp_comm hc] at hre
    have hnorm0 : ∫ u : SUN N, ‖f.fn u‖ ^ 2 ∂sunHaar N = 0 := by
      convert hre using 1
      congr 1; funext u
      simp only [Complex.reCLM_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ext u
    exact sunHaar_eq_zero_of_integral_norm_sq_eq_zero (polySubmodule_continuous f.mem) hnorm0 u

instance polyNormedAddCommGroup (B : ℕ) : NormedAddCommGroup (PolySpace N B) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (PolySpace N B) _ _ _ (polyInnerCore N B)

instance polyInnerProductSpace (B : ℕ) : InnerProductSpace ℂ (PolySpace N B) :=
  InnerProductSpace.ofCore (polyInnerCore N B).toCore

instance polyCompleteSpace (B : ℕ) : CompleteSpace (PolySpace N B) :=
  FiniteDimensional.completeSpace ℂ (PolySpace N B)

private theorem inner_self_re_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem clm_sum_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E →L[ℂ] E) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

private theorem polySpace_sum_fn {B : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → PolySpace N B) (u : SUN N) :
    (∑ i ∈ s, F i).fn u = ∑ i ∈ s, (F i).fn u := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((F a).fn u + ·) ih

theorem poly_inner_eq {B : ℕ} (f g : PolySpace N B) :
    ⟪f, g⟫_ℂ = ∫ u : SUN N, star (f.fn u) * g.fn u ∂sunHaar N := rfl

theorem poly_norm_sq_eq {B : ℕ} (f : PolySpace N B) :
    ‖f‖ ^ 2 = ∫ u : SUN N, ‖f.fn u‖ ^ 2 ∂sunHaar N := by
  have h1 : (‖f‖ ^ 2 : ℝ) = (⟪f, f⟫_ℂ).re := (inner_self_re_eq_norm_sq f).symm
  rw [h1, poly_inner_eq]
  have hc : Integrable (fun u : SUN N => star (f.fn u) * f.fn u) (sunHaar N) :=
    cintU ((polySubmodule_continuous f.mem).star.mul (polySubmodule_continuous f.mem))
  change Complex.reCLM (∫ u : SUN N, star (f.fn u) * f.fn u ∂sunHaar N) = _
  rw [← Complex.reCLM.integral_comp_comm hc]
  congr 1; funext u
  simp only [Complex.reCLM_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

def polyDerivLin (B : ℕ) (a : Axis N) : PolySpace N B →ₗ[ℂ] PolySpace N B where
  toFun f := ⟨sunAxisDeriv a f.fn, (polySubmodule_hasDeriv_and_mem a f.mem).2⟩
  map_add' f g := by ext u; exact sunAxisDeriv_add a f.mem g.mem u
  map_smul' c f := by ext u; exact sunAxisDeriv_smul a c f.mem u

def polyDerivCLM (B : ℕ) (a : Axis N) : PolySpace N B →L[ℂ] PolySpace N B :=
  (polyDerivLin B a).toContinuousLinearMap

theorem polyDeriv_skew {B : ℕ} (a : Axis N) (f g : PolySpace N B) :
    ⟪polyDerivLin B a f, g⟫_ℂ = -⟪f, polyDerivLin B a g⟫_ℂ := by
  rw [poly_inner_eq, poly_inner_eq]
  exact sunHaar_left_ibp_complex a
    (polySubmodule_continuous f.mem)
    (polySubmodule_continuous (polyDerivLin B a f).mem)
    (polySubmodule_continuous g.mem)
    (polySubmodule_continuous (polyDerivLin B a g).mem)
    (polySubmodule_hasDeriv_and_mem a f.mem).1
    (polySubmodule_hasDeriv_and_mem a g.mem).1

def polyCasimirLin (B : ℕ) : PolySpace N B →ₗ[ℂ] PolySpace N B :=
  -∑ a : Axis N, (polyDerivLin B a).comp (polyDerivLin B a)

private theorem polyCasimirLin_fn {B : ℕ} (g : PolySpace N B) (u : SUN N) :
    (polyCasimirLin B g).fn u = -∑ a : Axis N, sunAxisDeriv a (sunAxisDeriv a g.fn) u := by
  unfold polyCasimirLin
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  change -(∑ a : Axis N, polyDerivLin B a (polyDerivLin B a g)).fn u = _
  rw [polySpace_sum_fn]; rfl

theorem polyCasimir_inner {B : ℕ} (f g : PolySpace N B) :
    ⟪f, polyCasimirLin B g⟫_ℂ = ∑ a : Axis N, ⟪polyDerivLin B a f, polyDerivLin B a g⟫_ℂ := by
  unfold polyCasimirLin
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply, inner_neg_right,
    inner_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  exact (polyDeriv_skew a f (polyDerivLin B a g)).symm

theorem polyCasimir_isSymmetric (B : ℕ) : (polyCasimirLin (N := N) B).IsSymmetric := by
  intro f g
  rw [polyCasimir_inner, ← inner_conj_symm (polyCasimirLin B f) g, polyCasimir_inner]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro a _
  exact inner_conj_symm _ _

theorem polyCasimir_nonneg {B : ℕ} (f : PolySpace N B) :
    0 ≤ (⟪f, polyCasimirLin B f⟫_ℂ).re := by
  rw [polyCasimir_inner, Complex.re_sum]
  apply Finset.sum_nonneg; intro a _
  rw [inner_self_re_eq_norm_sq]
  exact sq_nonneg _

theorem polyCasimir_comm_deriv (B : ℕ) (b : Axis N) (f : PolySpace N B) :
    polyCasimirLin B (polyDerivLin B b f) = polyDerivLin B b (polyCasimirLin B f) := by
  ext u
  have hdiff : (polyCasimirLin B (polyDerivLin B b f)).fn u -
      (polyDerivLin B b (polyCasimirLin B f)).fn u = 0 := by
    have hL : (polyCasimirLin B (polyDerivLin B b f)).fn u =
        -∑ a : Axis N, sunAxisDeriv a (sunAxisDeriv a (sunAxisDeriv b f.fn)) u := by
      rw [polyCasimirLin_fn]; rfl
    have hR : (polyDerivLin B b (polyCasimirLin B f)).fn u =
        -∑ a : Axis N, sunAxisDeriv b (sunAxisDeriv a (sunAxisDeriv a f.fn)) u := by
      have hfn : (polyCasimirLin B f).fn =
          -∑ a : Axis N, sunAxisDeriv a (sunAxisDeriv a f.fn) := by
        funext v
        rw [polyCasimirLin_fn]; simp
      change sunAxisDeriv b (polyCasimirLin B f).fn u = _
      rw [hfn]
      have hneg : sunAxisDeriv b (-∑ a : Axis N, sunAxisDeriv a (sunAxisDeriv a f.fn)) u =
          -sunAxisDeriv b (∑ a : Axis N, sunAxisDeriv a (sunAxisDeriv a f.fn)) u := by
        have hm : (∑ a : Axis N, sunAxisDeriv a (sunAxisDeriv a f.fn)) ∈ polySubmodule N B :=
          Submodule.sum_mem _ fun a _ =>
            (polySubmodule_hasDeriv_and_mem a (polySubmodule_hasDeriv_and_mem a f.mem).2).2
        have h1 := sunAxisDeriv_smul b (-1 : ℂ) hm u
        simpa [neg_one_smul] using h1
      rw [hneg]; congr 1
      have hsum_d : ∀ (s : Finset (Axis N)),
          sunAxisDeriv b (∑ a ∈ s, sunAxisDeriv a (sunAxisDeriv a f.fn)) u =
            ∑ a ∈ s, sunAxisDeriv b (sunAxisDeriv a (sunAxisDeriv a f.fn)) u := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            sunAxisDeriv_add b
              (polySubmodule_hasDeriv_and_mem a (polySubmodule_hasDeriv_and_mem a f.mem).2).2
              (Submodule.sum_mem _ fun d _ =>
                (polySubmodule_hasDeriv_and_mem d (polySubmodule_hasDeriv_and_mem d f.mem).2).2) u,
            ih]
      exact hsum_d Finset.univ
    rw [hL, hR, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hsplit (a : Axis N) :
        sunAxisDeriv b (sunAxisDeriv a (sunAxisDeriv a f.fn)) u -
          sunAxisDeriv a (sunAxisDeriv a (sunAxisDeriv b f.fn)) u =
        -(sunAxisDeriv a (sunAxisDeriv b (sunAxisDeriv a f.fn)) u -
            sunAxisDeriv b (sunAxisDeriv a (sunAxisDeriv a f.fn)) u) -
          sunAxisDeriv a (fun v => sunAxisDeriv a (sunAxisDeriv b f.fn) v -
            sunAxisDeriv b (sunAxisDeriv a f.fn) v) u := by
      have hm1 : sunAxisDeriv a (sunAxisDeriv b f.fn) ∈ polySubmodule N B :=
        (polySubmodule_hasDeriv_and_mem a (polySubmodule_hasDeriv_and_mem b f.mem).2).2
      have hm2 : sunAxisDeriv b (sunAxisDeriv a f.fn) ∈ polySubmodule N B :=
        (polySubmodule_hasDeriv_and_mem b (polySubmodule_hasDeriv_and_mem a f.mem).2).2
      have hsub : sunAxisDeriv a (fun v => sunAxisDeriv a (sunAxisDeriv b f.fn) v -
            sunAxisDeriv b (sunAxisDeriv a f.fn) v) u =
          sunAxisDeriv a (sunAxisDeriv a (sunAxisDeriv b f.fn)) u -
            sunAxisDeriv a (sunAxisDeriv b (sunAxisDeriv a f.fn)) u := by
        have h1 : (fun v => sunAxisDeriv a (sunAxisDeriv b f.fn) v -
            sunAxisDeriv b (sunAxisDeriv a f.fn) v) =
            sunAxisDeriv a (sunAxisDeriv b f.fn) + (-1 : ℂ) • sunAxisDeriv b (sunAxisDeriv a f.fn) := by
          funext v; simp [sub_eq_add_neg]
        rw [h1, sunAxisDeriv_add a hm1 ((polySubmodule N B).smul_mem (-1 : ℂ) hm2) u,
          sunAxisDeriv_smul a (-1 : ℂ) hm2 u]
        ring
      rw [hsub]; ring
    simp_rw [hsplit]
    have hterm1 (a : Axis N) :
        sunAxisDeriv a (sunAxisDeriv b (sunAxisDeriv a f.fn)) u -
          sunAxisDeriv b (sunAxisDeriv a (sunAxisDeriv a f.fn)) u =
          ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv c (sunAxisDeriv a f.fn) u :=
      sunAxisDeriv_comm a b (polySubmodule_hasDeriv_and_mem a f.mem).2 u
    have hterm2 (a : Axis N) :
        sunAxisDeriv a (fun v => sunAxisDeriv a (sunAxisDeriv b f.fn) v -
            sunAxisDeriv b (sunAxisDeriv a f.fn) v) u =
          ∑ c : Axis N, (structConst N a b c : ℂ) * sunAxisDeriv a (sunAxisDeriv c f.fn) u := by
      have heq : (fun v => sunAxisDeriv a (sunAxisDeriv b f.fn) v -
            sunAxisDeriv b (sunAxisDeriv a f.fn) v) =
          ∑ c : Axis N, (structConst N a b c : ℂ) • sunAxisDeriv c f.fn := by
        funext v
        rw [sunAxisDeriv_comm a b f.mem v]
        simp
      rw [heq]
      have hsum_d : ∀ (s : Finset (Axis N)),
          sunAxisDeriv a (∑ c ∈ s, (structConst N a b c : ℂ) • sunAxisDeriv c f.fn) u =
            ∑ c ∈ s, (structConst N a b c : ℂ) * sunAxisDeriv a (sunAxisDeriv c f.fn) u := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
        | insert c s hc ih =>
          rw [Finset.sum_insert hc, Finset.sum_insert hc,
            sunAxisDeriv_add a ((polySubmodule N B).smul_mem _ (polySubmodule_hasDeriv_and_mem c f.mem).2)
              (Submodule.sum_mem _ fun d _ =>
                (polySubmodule N B).smul_mem _ (polySubmodule_hasDeriv_and_mem d f.mem).2) u,
            sunAxisDeriv_smul a _ (polySubmodule_hasDeriv_and_mem c f.mem).2 u, ih]
      exact hsum_d Finset.univ
    simp_rw [hterm1, hterm2, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hswap : ∑ a : Axis N, ∑ c : Axis N, (structConst N a b c : ℂ) *
          sunAxisDeriv c (sunAxisDeriv a f.fn) u =
        -∑ a : Axis N, ∑ c : Axis N, (structConst N a b c : ℂ) *
          sunAxisDeriv a (sunAxisDeriv c f.fn) u := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro c _
      rw [structConst_swap13 a b c]; push_cast; ring
    rw [hswap]; ring
  exact sub_eq_zero.mp hdiff

def polyLift (B : ℕ) : PolySpace N B →L[ℂ] PolySpace N (B + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => ⟨f.fn, polySubmodule_mono f.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def polyConj (B : ℕ) (f : PolySpace N B) : PolySpace N B :=
  ⟨fun u => star (f.fn u), polySubmodule_star_mem f.mem⟩

theorem polyCasimir_conj {B : ℕ} (f : PolySpace N B) (lam : ℝ)
    (hf : polyCasimirLin B f = (lam : ℂ) • f) :
    polyCasimirLin B (polyConj B f) = (lam : ℂ) • polyConj B f := by
  ext u
  rw [polyCasimirLin_fn]
  have hterm (a : Axis N) :
      sunAxisDeriv a (sunAxisDeriv a (polyConj B f).fn) u =
        star (sunAxisDeriv a (sunAxisDeriv a f.fn) u) := by
    have h1 : sunAxisDeriv a (polyConj B f).fn = fun v => star (sunAxisDeriv a f.fn v) :=
      funext fun v => sunAxisDeriv_star a f.mem v
    rw [h1]
    exact sunAxisDeriv_star a (polySubmodule_hasDeriv_and_mem a f.mem).2 u
  simp_rw [hterm, ← star_sum, ← star_neg]
  have h0 := congrArg (fun g : PolySpace N B => g.fn u) hf
  rw [polyCasimirLin_fn] at h0
  rw [h0]
  change star ((lam : ℂ) * f.fn u) = (lam : ℂ) * star (f.fn u)
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem casimir_tensor_shift_upper {B : ℕ} {f h : PolySpace N B} {lam mu : ℝ}
    (hf : polyCasimirLin B f = (lam : ℂ) • f)
    (hh : polyCasimirLin B h = (mu : ℂ) • h)
    (r s : Fin N)
    (hne : ∫ u : SUN N, star (h.fn u) * (u.val r s * f.fn u) ∂sunHaar N ≠ 0) :
    Real.sqrt mu ≤ Real.sqrt lam + Real.sqrt (fundamentalCasimir N) := by
  have hlam0 : 0 ≤ lam := by
    by_cases hf0 : f = 0
    · subst hf0; exfalso; apply hne
      have h0 : ∀ u : SUN N, star (h.fn u) * (u.val r s * (0 : PolySpace N B).fn u) = 0 := fun u => by
        change star (h.fn u) * (u.val r s * 0) = 0; simp
      simp_rw [h0]; exact integral_zero _ _
    · have hnn := polyCasimir_nonneg f
      rw [hf, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_re_eq_norm_sq] at hnn
      have hn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
      nlinarith
  have hmu0 : 0 ≤ mu := by
    by_cases hh0 : h = 0
    · subst hh0; exfalso; apply hne
      have h0 : ∀ u : SUN N, star ((0 : PolySpace N B).fn u) * (u.val r s * f.fn u) = 0 := fun u => by
        change star (0 : ℂ) * (u.val r s * f.fn u) = 0; simp
      simp_rw [h0]; exact integral_zero _ _
    · have hnn := polyCasimir_nonneg h
      rw [hh, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_re_eq_norm_sq] at hnn
      have hn : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh0)
      nlinarith
  let W : Submodule ℂ (PolySpace N B) := Module.End.eigenspace (polyCasimirLin B) (lam : ℂ)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (le_top : W ≤ ⊤)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let E := PiLp 2 (fun _ : Fin N => W)
  have : FiniteDimensional ℂ E := inferInstance
  have : CompleteSpace E := inferInstance
  let Ψ : E →L[ℂ] PolySpace N (B + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun φ =>
          ⟨fun u => ∑ k : Fin N, u.val k s * (φ.ofLp k).1.fn u, by
            have heq : (fun u : SUN N => ∑ k : Fin N, u.val k s * (φ.ofLp k).1.fn u) =
                ∑ k : Fin N, (fun u : SUN N => sunGen N (false, k, s) u * (φ.ofLp k).1.fn u) := by
              funext u; simp [sunGen]
            rw [heq]
            exact Submodule.sum_mem _ fun k _ => polySubmodule_mul_gen (false, k, s) (φ.ofLp k).1.mem⟩
        map_add' := fun φ1 φ2 => by
          ext u; change (∑ k : Fin N, u.val k s * ((φ1.ofLp k).1.fn u + (φ2.ofLp k).1.fn u)) =
            (∑ k : Fin N, u.val k s * (φ1.ofLp k).1.fn u) + (∑ k : Fin N, u.val k s * (φ2.ofLp k).1.fn u)
          simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun c φ => by
          ext u; change (∑ k : Fin N, u.val k s * (c * (φ.ofLp k).1.fn u)) =
            c * (∑ k : Fin N, u.val k s * (φ.ofLp k).1.fn u)
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring }
  let D_op : Axis N → E →L[ℂ] E := fun a =>
    LinearMap.toContinuousLinearMap
      { toFun := fun φ => WithLp.toLp 2 fun l : Fin N =>
          ⟨polyDerivLin B a (φ.ofLp l).1, by
            rw [Module.End.mem_eigenspace_iff, polyCasimir_comm_deriv,
              Module.End.mem_eigenspace_iff.mp (φ.ofLp l).2, map_smul]⟩
        map_add' := fun φ1 φ2 => by
          apply (WithLp.equiv 2 (Fin N → W)).injective; funext l; apply Subtype.ext
          exact map_add (polyDerivLin B a) _ _
        map_smul' := fun c φ => by
          apply (WithLp.equiv 2 (Fin N → W)).injective; funext l; apply Subtype.ext
          exact map_smul (polyDerivLin B a) c _ }
  let T_op : Axis N → E →L[ℂ] E := fun a =>
    LinearMap.toContinuousLinearMap
      { toFun := fun φ => WithLp.toLp 2 fun l : Fin N =>
          ∑ k : Fin N, ((sunLieBasis N a).val k l) • φ.ofLp k
        map_add' := fun φ1 φ2 => by
          apply (WithLp.equiv 2 (Fin N → W)).injective; funext l; apply Subtype.ext
          change (∑ k : Fin N, ((sunLieBasis N a).val k l) • (φ1.ofLp k + φ2.ofLp k)).1 =
            (∑ k : Fin N, ((sunLieBasis N a).val k l) • φ1.ofLp k +
             ∑ k : Fin N, ((sunLieBasis N a).val k l) • φ2.ofLp k).1
          congr 1; simp [Finset.sum_add_distrib, smul_add]
        map_smul' := fun c φ => by
          apply (WithLp.equiv 2 (Fin N → W)).injective; funext l; apply Subtype.ext
          change (∑ k : Fin N, ((sunLieBasis N a).val k l) • (c • φ.ofLp k)).1 =
            (c • ∑ k : Fin N, ((sunLieBasis N a).val k l) • φ.ofLp k).1
          congr 1; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _; exact smul_comm _ _ _ }
  have hInter (a : Axis N) (φ : E) :
      polyDerivLin (B + 1) a (Ψ φ) = Ψ ((D_op a + T_op a) φ) := by
    ext u
    have hsum_d : ∀ (S : Finset (Fin N)),
        sunAxisDeriv a (fun v => ∑ k ∈ S, v.val k s * (φ.ofLp k).1.fn v) u =
          ∑ k ∈ S, (sunGenDeriv N a (false, k, s) u * (φ.ofLp k).1.fn u +
            u.val k s * sunAxisDeriv a (φ.ofLp k).1.fn u) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).deriv
      | insert k S hk ih =>
        have hrew : (fun v : SUN N => ∑ j ∈ insert k S, v.val j s * (φ.ofLp j).1.fn v) =
            (fun v => v.val k s * (φ.ofLp k).1.fn v) +
            (fun v => ∑ j ∈ S, v.val j s * (φ.ofLp j).1.fn v) := by
          funext v; exact Finset.sum_insert hk
        have hm_k : (fun v : SUN N => v.val k s * (φ.ofLp k).1.fn v) ∈ polySubmodule N (B + 1) :=
          polySubmodule_mul_gen (false, k, s) (φ.ofLp k).1.mem
        have hm_S : (fun v : SUN N => ∑ j ∈ S, v.val j s * (φ.ofLp j).1.fn v) ∈ polySubmodule N (B + 1) := by
          have heq : (fun v : SUN N => ∑ j ∈ S, v.val j s * (φ.ofLp j).1.fn v) =
              ∑ j ∈ S, (fun v : SUN N => v.val j s * (φ.ofLp j).1.fn v) := by funext v; simp
          rw [heq]
          exact Submodule.sum_mem _ fun j _ => polySubmodule_mul_gen (false, j, s) (φ.ofLp j).1.mem
        rw [hrew, Finset.sum_insert hk, sunAxisDeriv_add a hm_k hm_S u, ih]
        congr 1
        have hgen_mem : sunGen N (false, k, s) ∈ polySubmodule N 1 :=
          Submodule.subset_span ⟨fun _ => some (false, k, s), funext fun w => by simp [sunMonomial]⟩
        have hmul := sunAxisDeriv_mul a hgen_mem (φ.ofLp k).1.mem u
        have hdg : sunAxisDeriv a (sunGen N (false, k, s)) u = sunGenDeriv N a (false, k, s) u :=
          (sunGen_hasDeriv a (false, k, s) u).deriv
        simpa [sunGen, hdg] using hmul
    change sunAxisDeriv a (fun v => ∑ k : Fin N, v.val k s * (φ.ofLp k).1.fn v) u = _
    rw [hsum_d Finset.univ]
    simp only [sunGenDeriv, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ l : Fin N, ∑ k : Fin N, (sunLieBasis N a).val k l * u.val l s * (φ.ofLp k).1.fn u) +
        (∑ k : Fin N, u.val k s * sunAxisDeriv a (φ.ofLp k).1.fn u) =
      ∑ l : Fin N, u.val l s * (sunAxisDeriv a (φ.ofLp l).1.fn u +
        (∑ k : Fin N, (sunLieBasis N a).val k l • φ.ofLp k).1.fn u)
    have hval_sum (l : Fin N) :
        (∑ k : Fin N, (sunLieBasis N a).val k l • φ.ofLp k).1.fn u =
          ∑ k : Fin N, (sunLieBasis N a).val k l * (φ.ofLp k).1.fn u := by
      have hsub : ∀ (S : Finset (Fin N)) (F : Fin N → W), (∑ k ∈ S, F k).1.fn u = ∑ k ∈ S, (F k).1.fn u := by
        intro S F; classical
        induction S using Finset.induction_on with
        | empty => rfl
        | insert k S hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          exact congrArg ((F k).1.fn u + ·) ih
      rw [hsub]; rfl
    simp_rw [hval_sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _; ring
  let K_tens : E →L[ℂ] E := -∑ a : Axis N, (D_op a + T_op a) * (D_op a + T_op a)
  have hK_tens_apply (φ : E) :
      K_tens φ = -∑ a : Axis N, (D_op a + T_op a) ((D_op a + T_op a) φ) := by
    change -((∑ a : Axis N, (D_op a + T_op a) * (D_op a + T_op a)) φ) = _
    rw [clm_sum_apply]; rfl
  have hΨ_sum : ∀ (S : Finset (Axis N)) (F : Axis N → E), Ψ (∑ a ∈ S, F a) = ∑ a ∈ S, Ψ (F a) := by
    intro S F; classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Ψ.toLinearMap.map_zero
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Ψ.toLinearMap.map_add _ _).trans (congrArg (Ψ (F a) + ·) ih)
  have hK_inter (φ : E) : polyCasimirLin (B + 1) (Ψ φ) = Ψ (K_tens φ) := by
    have hΨ_neg (x : E) : Ψ (-x) = -Ψ x := Ψ.toLinearMap.map_neg x
    rw [hK_tens_apply, hΨ_neg, hΨ_sum]
    unfold polyCasimirLin
    rw [LinearMap.neg_apply, LinearMap.sum_apply]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    rw [LinearMap.comp_apply, hInter a φ, hInter a ((D_op a + T_op a) φ)]
  have hDT_skew (a : Axis N) (φ1 φ2 : E) :
      ⟪(D_op a + T_op a) φ1, φ2⟫_ℂ = -⟪φ1, (D_op a + T_op a) φ2⟫_ℂ := by
    have hD_skew : ⟪D_op a φ1, φ2⟫_ℂ = -⟪φ1, D_op a φ2⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _
      exact polyDeriv_skew a (φ1.ofLp l).1 (φ2.ofLp l).1
    have hT_skew : ⟪T_op a φ1, φ2⟫_ℂ = -⟪φ1, T_op a φ2⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hL : ∑ l : Fin N, ⟪(T_op a φ1).ofLp l, φ2.ofLp l⟫_ℂ =
          ∑ l : Fin N, ∑ k : Fin N, star ((sunLieBasis N a).val k l) * ⟪φ1.ofLp k, φ2.ofLp l⟫_ℂ := by
        apply Finset.sum_congr rfl; intro l _
        change ⟪∑ k : Fin N, ((sunLieBasis N a).val k l : ℂ) • φ1.ofLp k, φ2.ofLp l⟫_ℂ = _
        rw [sum_inner]
        apply Finset.sum_congr rfl; intro k _
        rw [inner_smul_left]; rfl
      have hR : ∑ k : Fin N, ⟪φ1.ofLp k, (T_op a φ2).ofLp k⟫_ℂ =
          ∑ k : Fin N, ∑ l : Fin N, (sunLieBasis N a).val l k * ⟪φ1.ofLp k, φ2.ofLp l⟫_ℂ := by
        apply Finset.sum_congr rfl; intro k _
        change ⟪φ1.ofLp k, ∑ l : Fin N, ((sunLieBasis N a).val l k : ℂ) • φ2.ofLp l⟫_ℂ = _
        rw [inner_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [inner_smul_right]
      rw [hL, hR, Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _
      have hsk : star ((sunLieBasis N a).val k l) = -(sunLieBasis N a).val l k := by
        have h := congrFun (congrFun (lie_skew (sunLieBasis N a)) l) k
        simpa [Matrix.conjTranspose_apply] using h
      rw [hsk]; ring
    change ⟪D_op a φ1 + T_op a φ1, φ2⟫_ℂ = -⟪φ1, D_op a φ2 + T_op a φ2⟫_ℂ
    rw [inner_add_left, inner_add_right, hD_skew, hT_skew]
    ring
  have hK_tens_inner (φ : E) :
      ⟪φ, K_tens φ⟫_ℂ = ∑ a : Axis N, ⟪(D_op a + T_op a) φ, (D_op a + T_op a) φ⟫_ℂ := by
    rw [hK_tens_apply, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    exact (hDT_skew a φ ((D_op a + T_op a) φ)).symm
  have hK_tens_sa : ∀ φ1 φ2 : E, ⟪K_tens φ1, φ2⟫_ℂ = ⟪φ1, K_tens φ2⟫_ℂ := by
    intro φ1 φ2
    rw [hK_tens_apply, hK_tens_apply, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
    congr 1; apply Finset.sum_congr rfl; intro a _
    rw [hDT_skew a ((D_op a + T_op a) φ1) φ2, hDT_skew a φ1 ((D_op a + T_op a) φ2), neg_neg]
  let h1 : PolySpace N (B + 1) := polyLift B h
  have hh1_eig : polyCasimirLin (B + 1) h1 = (mu : ℂ) • h1 := by
    ext u
    rw [polyCasimirLin_fn]
    have h0 := congrArg (fun g : PolySpace N B => g.fn u) hh
    rw [polyCasimirLin_fn] at h0
    exact h0
  let φ_star : E := (ContinuousLinearMap.adjoint Ψ) h1
  have hφ_eig : K_tens φ_star = (mu : ℂ) • φ_star := by
    apply ext_inner_left ℂ; intro ψ
    rw [← hK_tens_sa ψ φ_star]
    change ⟪K_tens ψ, (ContinuousLinearMap.adjoint Ψ) h1⟫_ℂ = ⟪ψ, (mu : ℂ) • (ContinuousLinearMap.adjoint Ψ) h1⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ← hK_inter ψ,
      polyCasimir_isSymmetric (B + 1) (Ψ ψ) h1, hh1_eig, inner_smul_right, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hφ_ne : φ_star ≠ 0 := by
    intro hz
    let φ0 : E := WithLp.toLp 2 fun k : Fin N =>
      if k = r then ⟨f, Module.End.mem_eigenspace_iff.mpr hf⟩ else 0
    have h0 : ⟪φ0, φ_star⟫_ℂ = 0 := by rw [hz, inner_zero_right]
    rw [ContinuousLinearMap.adjoint_inner_right] at h0
    have hΨ0 : (Ψ φ0).fn = fun u => u.val r s * f.fn u := by
      funext u
      change ∑ k : Fin N, u.val k s * (φ0.ofLp k).1.fn u = u.val r s * f.fn u
      rw [Finset.sum_eq_single r]
      · simp [φ0]
      · intro k _ hkr
        have hzero : (φ0.ofLp k).1.fn u = 0 := by simp [φ0, hkr]; rfl
        rw [hzero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hinner : ⟪Ψ φ0, h1⟫_ℂ = star (∫ u : SUN N, star (h.fn u) * (u.val r s * f.fn u) ∂sunHaar N) := by
      rw [← inner_conj_symm, poly_inner_eq, hΨ0]; rfl
    rw [hinner] at h0
    exact hne (star_eq_zero.mp h0)
  have hD_norm : ∑ a : Axis N, ‖D_op a φ_star‖ ^ 2 = lam * ‖φ_star‖ ^ 2 := by
    have hre : ∀ a : Axis N, ‖D_op a φ_star‖ ^ 2 =
        ∑ l : Fin N, ‖polyDerivLin B a (φ_star.ofLp l).1‖ ^ 2 := fun a => by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    simp_rw [hre]
    rw [Finset.sum_comm]
    have hl (l : Fin N) : ∑ a : Axis N, ‖polyDerivLin B a (φ_star.ofLp l).1‖ ^ 2 =
        lam * ‖φ_star.ofLp l‖ ^ 2 := by
      have h1 : (∑ a : Axis N, ‖polyDerivLin B a (φ_star.ofLp l).1‖ ^ 2 : ℝ) =
          (⟪(φ_star.ofLp l).1, polyCasimirLin B (φ_star.ofLp l).1⟫_ℂ).re := by
        rw [polyCasimir_inner, Complex.re_sum]
        apply Finset.sum_congr rfl; intro a _
        exact (inner_self_re_eq_norm_sq _).symm
      rw [h1, Module.End.mem_eigenspace_iff.mp (φ_star.ofLp l).2, inner_smul_right,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        inner_self_re_eq_norm_sq]
      rfl
    simp_rw [hl]; rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
  have hT_norm : ∑ a : Axis N, ‖T_op a φ_star‖ ^ 2 = fundamentalCasimir N * ‖φ_star‖ ^ 2 := by
    have hpt (a : Axis N) : ‖T_op a φ_star‖ ^ 2 =
        ∫ u : SUN N, ∑ l : Fin N, ‖∑ k : Fin N, (sunLieBasis N a).val k l * (φ_star.ofLp k).1.fn u‖ ^ 2
          ∂sunHaar N := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hl (l : Fin N) : ‖(T_op a φ_star).ofLp l‖ ^ 2 =
          ∫ u : SUN N, ‖∑ k : Fin N, (sunLieBasis N a).val k l * (φ_star.ofLp k).1.fn u‖ ^ 2 ∂sunHaar N := by
        change ‖(∑ k : Fin N, (sunLieBasis N a).val k l • φ_star.ofLp k).1‖ ^ 2 = _
        rw [poly_norm_sq_eq]
        congr 1; funext u
        congr 1
        have hsub : ∀ (S : Finset (Fin N)) (F : Fin N → W), (∑ k ∈ S, F k).1.fn u = ∑ k ∈ S, (F k).1.fn u := by
          intro S F; classical
          induction S using Finset.induction_on with
          | empty => rfl
          | insert k S hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk]
            exact congrArg ((F k).1.fn u + ·) ih
        rw [hsub]; rfl
      simp_rw [hl]
      rw [← integral_finset_sum]
      intro l _
      exact cintU ((continuous_finset_sum _ fun k _ =>
        continuous_const.mul (polySubmodule_continuous (φ_star.ofLp k).1.mem)).norm.pow 2)
    simp_rw [hpt]
    rw [← integral_finset_sum]
    · have hpoint (u : SUN N) :
          ∑ a : Axis N, ∑ l : Fin N, ‖∑ k : Fin N, (sunLieBasis N a).val k l * (φ_star.ofLp k).1.fn u‖ ^ 2 =
            fundamentalCasimir N * ∑ k : Fin N, ‖(φ_star.ofLp k).1.fn u‖ ^ 2 := by
        let v : Fin N → ℂ := fun k => (φ_star.ofLp k).1.fn u
        have hsk (a : Axis N) (l : Fin N) :
            ‖∑ k : Fin N, (sunLieBasis N a).val k l * v k‖ ^ 2 =
              ‖((sunLieBasis N a).val.mulVec (fun k => star (v k))) l‖ ^ 2 := by
          have hconj : star (∑ k : Fin N, (sunLieBasis N a).val k l * v k) =
              -(((sunLieBasis N a).val.mulVec (fun k => star (v k))) l) := by
            rw [star_sum, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro k _
            have h := congrFun (congrFun (lie_skew (sunLieBasis N a)) l) k
            simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
            rw [star_mul, mul_comm, h]; ring
          rw [← norm_star, hconj, norm_neg]
        change ∑ a : Axis N, ∑ l : Fin N, ‖∑ k : Fin N, (sunLieBasis N a).val k l * v k‖ ^ 2 =
          fundamentalCasimir N * ∑ k : Fin N, ‖v k‖ ^ 2
        simp_rw [hsk]
        have hfc := fundamental_casimir_vec_norm (N := N) (fun k => star (v k))
        simp only [norm_star] at hfc
        exact hfc
      simp_rw [hpoint, integral_const_mul]
      have hki (k : Fin N) : Integrable (fun u : SUN N => ‖(φ_star.ofLp k).1.fn u‖ ^ 2) (sunHaar N) :=
        cintU ((polySubmodule_continuous (φ_star.ofLp k).1.mem).norm.pow 2)
      rw [integral_finset_sum Finset.univ fun k _ => hki k]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl; intro k _
      exact (poly_norm_sq_eq (φ_star.ofLp k).1).symm
    · intro a _
      exact cintU (continuous_finset_sum _ fun l _ =>
        (continuous_finset_sum _ fun k _ =>
          continuous_const.mul (polySubmodule_continuous (φ_star.ofLp k).1.mem)).norm.pow 2)
  have hLHS_norm : ∑ a : Axis N, ‖(D_op a + T_op a) φ_star‖ ^ 2 = mu * ‖φ_star‖ ^ 2 := by
    have h1 := congrArg Complex.re (hK_tens_inner φ_star)
    rw [hφ_eig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inner_self_re_eq_norm_sq, Complex.re_sum] at h1
    have hR : ∑ a : Axis N, (⟪(D_op a + T_op a) φ_star, (D_op a + T_op a) φ_star⟫_ℂ).re =
        ∑ a : Axis N, ‖(D_op a + T_op a) φ_star‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      exact inner_self_re_eq_norm_sq _
    rw [hR] at h1
    exact h1.symm
  have htri := casimir_radius_triangle D_op T_op φ_star
  rw [hLHS_norm, hD_norm, hT_norm,
    Real.sqrt_mul hmu0, Real.sqrt_mul hlam0, Real.sqrt_mul (fundamentalCasimir_pos N).le,
    Real.sqrt_sq (norm_nonneg _)] at htri
  have hn_pos : 0 < ‖φ_star‖ := norm_pos_iff.mpr hφ_ne
  nlinarith

theorem casimir_tensor_shift_bound {B : ℕ} {f h : PolySpace N B} {lam mu : ℝ}
    (hf : polyCasimirLin B f = (lam : ℂ) • f)
    (hh : polyCasimirLin B h = (mu : ℂ) • h)
    (g : GenIdx N)
    (hne : ∫ u : SUN N, star (h.fn u) * (sunGen N g u * f.fn u) ∂sunHaar N ≠ 0) :
    |Real.sqrt mu - Real.sqrt lam| ≤ Real.sqrt (fundamentalCasimir N) := by
  rcases g with ⟨flag, r, s⟩
  cases flag
  · have h1 : Real.sqrt mu ≤ Real.sqrt lam + Real.sqrt (fundamentalCasimir N) :=
      casimir_tensor_shift_upper hf hh r s hne
    have hne_conj : ∫ u : SUN N, star ((polyConj B f).fn u) *
        (u.val r s * (polyConj B h).fn u) ∂sunHaar N ≠ 0 := by
      have heq : (fun u : SUN N => star ((polyConj B f).fn u) * (u.val r s * (polyConj B h).fn u)) =
          fun u => star (h.fn u) * (u.val r s * f.fn u) := by
        funext u; simp [polyConj]; ring
      rw [heq]; exact hne
    have h2 : Real.sqrt lam ≤ Real.sqrt mu + Real.sqrt (fundamentalCasimir N) :=
      casimir_tensor_shift_upper (polyCasimir_conj h mu hh) (polyCasimir_conj f lam hf) r s hne_conj
    rw [abs_le]; constructor <;> linarith
  · have hne_swap : ∫ u : SUN N, star (f.fn u) * (u.val r s * h.fn u) ∂sunHaar N ≠ 0 := by
      intro hz
      apply hne
      have hconj := Complex.conjCLE.integral_comp_comm (μ := sunHaar N)
        (fun u : SUN N => star (f.fn u) * (u.val r s * h.fn u))
      rw [hz, map_zero] at hconj
      simp only [Complex.conjCLE_apply, ← Complex.star_def] at hconj
      have heq : (fun u : SUN N => star (star (f.fn u) * (u.val r s * h.fn u))) =
          fun u => star (h.fn u) * (star (u.val r s) * f.fn u) := by
        funext u; rw [star_mul, star_mul, star_star]; ring
      rw [heq] at hconj
      exact hconj
    have h1 := casimir_tensor_shift_upper hh hf r s hne_swap
    have hne_conj : ∫ u : SUN N, star ((polyConj B h).fn u) *
        (u.val r s * (polyConj B f).fn u) ∂sunHaar N ≠ 0 := by
      have heq : (fun u : SUN N => star ((polyConj B h).fn u) * (u.val r s * (polyConj B f).fn u)) =
          fun u => star (f.fn u) * (u.val r s * h.fn u) := by
        funext u; simp [polyConj]; ring
      rw [heq]; exact hne_swap
    have h2 := casimir_tensor_shift_upper (polyCasimir_conj f lam hf) (polyCasimir_conj h mu hh) r s hne_conj
    rw [abs_le]; constructor <;> linarith

end SingleLinkPolynomialSpace

section MultiLinkGalerkinShellSystem

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cintM {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cfg N M → E} (hf : Continuous f) : Integrable f (cfgHaar N M) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

abbrev polyDim (N B : ℕ) [Fact (2 ≤ N)] : ℕ := Module.finrank ℂ (PolySpace N B)

def polyEigBasis (N B : ℕ) [Fact (2 ≤ N)] :
    OrthonormalBasis (Fin (polyDim N B)) ℂ (PolySpace N B) :=
  (polyCasimir_isSymmetric (N := N) B).eigenvectorBasis rfl

def polyEigVal (N B : ℕ) [Fact (2 ≤ N)] (α : Fin (polyDim N B)) : ℝ :=
  (polyCasimir_isSymmetric (N := N) B).eigenvalues rfl α

theorem polyEigVal_apply (B : ℕ) (α : Fin (polyDim N B)) :
    polyCasimirLin B (polyEigBasis N B α) = (polyEigVal N B α : ℂ) • polyEigBasis N B α :=
  (polyCasimir_isSymmetric (N := N) B).apply_eigenvectorBasis rfl α

theorem polyEigVal_nonneg (B : ℕ) (α : Fin (polyDim N B)) : 0 ≤ polyEigVal N B α := by
  have h := polyCasimir_nonneg (polyEigBasis N B α)
  rw [polyEigVal_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (polyEigBasis N B).orthonormal.1 α] at h
  simpa using h

abbrev MultiPolySpace (N M B : ℕ) [Fact (2 ≤ N)] :=
  EuclideanSpace ℂ (Fin M → Fin (polyDim N B))

def basisProd {M B : ℕ} (α : Fin M → Fin (polyDim N B)) (x : Cfg N M) : ℂ :=
  ∏ e : Fin M, (polyEigBasis N B (α e)).fn (x e)

theorem continuous_basisProd {M B : ℕ} (α : Fin M → Fin (polyDim N B)) :
    Continuous (basisProd (N := N) α) :=
  continuous_finset_prod _ fun e _ =>
    (polySubmodule_continuous (polyEigBasis N B (α e)).mem).comp (continuous_apply e)

theorem basis_pair_integral {ι : Type} [Fintype ι] {B : ℕ} (α β : ι → Fin (polyDim N B)) :
    ∫ x : ι → SUN N, (∏ e, star ((polyEigBasis N B (α e)).fn (x e)) *
      (polyEigBasis N B (β e)).fn (x e)) ∂Measure.pi (fun _ => sunHaar N) =
      if α = β then 1 else 0 := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (e : ι) (u : SUN N) => star ((polyEigBasis N B (α e)).fn u) *
      (polyEigBasis N B (β e)).fn u)]
  have heach (e : ι) :
      ∫ u : SUN N, star ((polyEigBasis N B (α e)).fn u) * (polyEigBasis N B (β e)).fn u ∂sunHaar N =
        if α e = β e then 1 else 0 := by
    change ⟪polyEigBasis N B (α e), polyEigBasis N B (β e)⟫_ℂ = _
    exact (orthonormal_iff_ite.mp (polyEigBasis N B).orthonormal) (α e) (β e)
  simp_rw [heach]
  by_cases hab : α = β
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    have hex : ∃ e : ι, α e ≠ β e := by
      by_contra h; push Not at h; exact hab (funext h)
    obtain ⟨e, he⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

theorem basisProd_orthonormal {M B : ℕ} (α β : Fin M → Fin (polyDim N B)) :
    ∫ x : Cfg N M, star (basisProd (N := N) α x) * basisProd (N := N) β x ∂cfgHaar N M =
      if α = β then 1 else 0 := by
  have hrew : (fun x : Cfg N M => star (basisProd (N := N) α x) * basisProd (N := N) β x) =
      fun x => ∏ e : Fin M, star ((polyEigBasis N B (α e)).fn (x e)) *
        (polyEigBasis N B (β e)).fn (x e) := by
    funext x; unfold basisProd; rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hrew]
  exact basis_pair_integral α β

def evalMultiPoly {M B : ℕ} (v : MultiPolySpace N M B) (x : Cfg N M) : ℂ :=
  ∑ α : Fin M → Fin (polyDim N B), v.ofLp α * basisProd (N := N) α x

theorem continuous_evalMultiPoly {M B : ℕ} (v : MultiPolySpace N M B) :
    Continuous (evalMultiPoly v) :=
  continuous_finset_sum _ fun α _ => continuous_const.mul (continuous_basisProd α)

theorem evalMultiPoly_inner {M B : ℕ} (u v : MultiPolySpace N M B) :
    ∫ x : Cfg N M, star (evalMultiPoly u x) * evalMultiPoly v x ∂cfgHaar N M = ⟪u, v⟫_ℂ := by
  have hrew : (fun x : Cfg N M => star (evalMultiPoly u x) * evalMultiPoly v x) =
      fun x => ∑ α : Fin M → Fin (polyDim N B), ∑ β : Fin M → Fin (polyDim N B),
        (star (u.ofLp α) * v.ofLp β) * (star (basisProd (N := N) α x) * basisProd (N := N) β x) := by
    funext x
    unfold evalMultiPoly
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro β _
    rw [star_mul]; ring
  rw [hrew, integral_finset_sum]
  · have hinner (α : Fin M → Fin (polyDim N B)) :
        ∫ x : Cfg N M, ∑ β : Fin M → Fin (polyDim N B),
          (star (u.ofLp α) * v.ofLp β) * (star (basisProd (N := N) α x) * basisProd (N := N) β x)
          ∂cfgHaar N M = star (u.ofLp α) * v.ofLp α := by
      rw [integral_finset_sum]
      · simp_rw [integral_const_mul, basisProd_orthonormal]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα; simp [Ne.symm hβα]
        · intro h; exact absurd (Finset.mem_univ α) h
      · intro β _
        exact cintM (continuous_const.mul ((continuous_basisProd α).star.mul (continuous_basisProd β)))
    simp_rw [hinner]
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl; intro α _
    change star (u.ofLp α) * v.ofLp α = v.ofLp α * star (u.ofLp α)
    ring
  · intro α _
    exact cintM (continuous_finset_sum _ fun β _ =>
      continuous_const.mul ((continuous_basisProd α).star.mul (continuous_basisProd β)))

theorem evalMultiPoly_norm_sq {M B : ℕ} (v : MultiPolySpace N M B) :
    ∫ x : Cfg N M, ‖evalMultiPoly v x‖ ^ 2 ∂cfgHaar N M = ‖v‖ ^ 2 := by
  have h1 := congrArg Complex.re (evalMultiPoly_inner v v)
  have hL : (∫ x : Cfg N M, star (evalMultiPoly v x) * evalMultiPoly v x ∂cfgHaar N M).re =
      ∫ x : Cfg N M, ‖evalMultiPoly v x‖ ^ 2 ∂cfgHaar N M := by
    have hc : Integrable (fun x : Cfg N M => star (evalMultiPoly v x) * evalMultiPoly v x) (cfgHaar N M) :=
      cintM ((continuous_evalMultiPoly v).star.mul (continuous_evalMultiPoly v))
    change Complex.reCLM (∫ x : Cfg N M, star (evalMultiPoly v x) * evalMultiPoly v x ∂cfgHaar N M) = _
    rw [← Complex.reCLM.integral_comp_comm hc]
    congr 1; funext x
    simp only [Complex.reCLM_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hR : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_re_eq_norm_sq v
  exact hL.symm.trans (h1.trans hR)

def evalMultiPolyDeriv {M B : ℕ} (e : Fin M) (a : Axis N) (v : MultiPolySpace N M B)
    (x : Cfg N M) : ℂ :=
  ∑ α : Fin M → Fin (polyDim N B), v.ofLp α *
    (sunAxisDeriv a (polyEigBasis N B (α e)).fn (x e) *
      ∏ e' ∈ Finset.univ.erase e, (polyEigBasis N B (α e')).fn (x e'))

theorem continuous_evalMultiPolyDeriv {M B : ℕ} (e : Fin M) (a : Axis N)
    (v : MultiPolySpace N M B) : Continuous (evalMultiPolyDeriv e a v) :=
  continuous_finset_sum _ fun α _ => continuous_const.mul
    (((polySubmodule_continuous (polySubmodule_hasDeriv_and_mem a (polyEigBasis N B (α e)).mem).2).comp
      (continuous_apply e)).mul
      (continuous_finset_prod _ fun e' _ =>
        (polySubmodule_continuous (polyEigBasis N B (α e')).mem).comp (continuous_apply e')))

theorem evalMultiPoly_hasDeriv {M B : ℕ} (e : Fin M) (a : Axis N)
    (v : MultiPolySpace N M B) (x : Cfg N M) :
    HasDerivAt (fun t : ℝ => evalMultiPoly v (cfgRotate e a t x))
      (evalMultiPolyDeriv e a v x) 0 := by
  unfold evalMultiPoly evalMultiPolyDeriv
  refine HasDerivAt.fun_sum fun α _ => ?_
  have hprod : (fun t : ℝ => basisProd (N := N) α (cfgRotate e a t x)) =
      fun t => (polyEigBasis N B (α e)).fn (axisPath N a t * x e) *
        ∏ e' ∈ Finset.univ.erase e, (polyEigBasis N B (α e')).fn (x e') := by
    funext t
    unfold basisProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    · simp [cfgRotate]
    · apply Finset.prod_congr rfl; intro e' he'
      simp [cfgRotate, Function.update_of_ne (Finset.ne_of_mem_erase he')]
  simp_rw [congrFun hprod]
  exact (((polySubmodule_hasDeriv_and_mem a (polyEigBasis N B (α e)).mem).1 (x e)).mul_const _).const_mul _

def toComplexMultiState {M B : ℕ} (v : MultiPolySpace N M B) : ComplexMultiState N M where
  re :=
    { wave := fun x => (evalMultiPoly v x).re
      grad := fun e a x => (evalMultiPolyDeriv e a v x).re
      cont := Complex.continuous_re.comp (continuous_evalMultiPoly v)
      grad_cont := fun e a => Complex.continuous_re.comp (continuous_evalMultiPolyDeriv e a v)
      deriv_eq := fun e a x =>
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (evalMultiPoly_hasDeriv e a v x)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) }
  im :=
    { wave := fun x => (evalMultiPoly v x).im
      grad := fun e a x => (evalMultiPolyDeriv e a v x).im
      cont := Complex.continuous_im.comp (continuous_evalMultiPoly v)
      grad_cont := fun e a => Complex.continuous_im.comp (continuous_evalMultiPolyDeriv e a v)
      deriv_eq := fun e a x =>
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (evalMultiPoly_hasDeriv e a v x)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) }

theorem toComplexMultiState_mass {M B : ℕ} (v : MultiPolySpace N M B) :
    complexMultiMass (toComplexMultiState v) = ‖v‖ ^ 2 := by
  unfold complexMultiMass multiMass toComplexMultiState
  have hi_re : Integrable (fun x : Cfg N M => (evalMultiPoly v x).re ^ 2) (cfgHaar N M) :=
    cintM ((Complex.continuous_re.comp (continuous_evalMultiPoly v)).pow 2)
  have hi_im : Integrable (fun x : Cfg N M => (evalMultiPoly v x).im ^ 2) (cfgHaar N M) :=
    cintM ((Complex.continuous_im.comp (continuous_evalMultiPoly v)).pow 2)
  rw [← integral_add hi_re hi_im]
  have hpt (x : Cfg N M) :
      (evalMultiPoly v x).re ^ 2 + (evalMultiPoly v x).im ^ 2 = ‖evalMultiPoly v x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp_rw [hpt]
  exact evalMultiPoly_norm_sq v

theorem toComplexMultiState_linkKin {M B : ℕ} (e : Fin M) (v : MultiPolySpace N M B) :
    linkKin e (toComplexMultiState v).re + linkKin e (toComplexMultiState v).im =
      ∑ α : Fin M → Fin (polyDim N B), polyEigVal N B (α e) * ‖v.ofLp α‖ ^ 2 := by
  unfold linkKin toComplexMultiState
  have hi_re : Integrable (fun x : Cfg N M => ∑ a : Axis N, (evalMultiPolyDeriv e a v x).re ^ 2) (cfgHaar N M) :=
    cintM (continuous_finset_sum _ fun a _ => (Complex.continuous_re.comp (continuous_evalMultiPolyDeriv e a v)).pow 2)
  have hi_im : Integrable (fun x : Cfg N M => ∑ a : Axis N, (evalMultiPolyDeriv e a v x).im ^ 2) (cfgHaar N M) :=
    cintM (continuous_finset_sum _ fun a _ => (Complex.continuous_im.comp (continuous_evalMultiPolyDeriv e a v)).pow 2)
  rw [← integral_add hi_re hi_im]
  have hpt (x : Cfg N M) :
      (∑ a : Axis N, (evalMultiPolyDeriv e a v x).re ^ 2) +
        (∑ a : Axis N, (evalMultiPolyDeriv e a v x).im ^ 2) =
      ∑ a : Axis N, (star (evalMultiPolyDeriv e a v x) * evalMultiPolyDeriv e a v x).re := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_apply]; ring
  simp_rw [hpt]
  have hki (a : Axis N) : Integrable (fun x : Cfg N M =>
      (star (evalMultiPolyDeriv e a v x) * evalMultiPolyDeriv e a v x).re) (cfgHaar N M) :=
    cintM (Complex.continuous_re.comp ((continuous_evalMultiPolyDeriv e a v).star.mul (continuous_evalMultiPolyDeriv e a v)))
  rw [integral_finset_sum Finset.univ fun a _ => hki a]
  have hterm (a : Axis N) :
      ∫ x : Cfg N M, (star (evalMultiPolyDeriv e a v x) * evalMultiPolyDeriv e a v x).re ∂cfgHaar N M =
        (∑ α : Fin M → Fin (polyDim N B), ∑ β : Fin M → Fin (polyDim N B),
          (star (v.ofLp α) * v.ofLp β) *
            (if ∀ e' ≠ e, α e' = β e' then
              ⟪polyDerivLin B a (polyEigBasis N B (α e)), polyDerivLin B a (polyEigBasis N B (β e))⟫_ℂ
             else 0)).re := by
    have hc : Integrable (fun x : Cfg N M => star (evalMultiPolyDeriv e a v x) * evalMultiPolyDeriv e a v x) (cfgHaar N M) :=
      cintM ((continuous_evalMultiPolyDeriv e a v).star.mul (continuous_evalMultiPolyDeriv e a v))
    have hre := Complex.reCLM.integral_comp_comm hc
    change ∫ x : Cfg N M, Complex.reCLM (star (evalMultiPolyDeriv e a v x) * evalMultiPolyDeriv e a v x) ∂cfgHaar N M = _
    rw [hre]
    let dB : (Fin M → Fin (polyDim N B)) → Cfg N M → ℂ := fun α x =>
      sunAxisDeriv a (polyEigBasis N B (α e)).fn (x e) *
        ∏ e' ∈ Finset.univ.erase e, (polyEigBasis N B (α e')).fn (x e')
    have hdB_cont (α : Fin M → Fin (polyDim N B)) : Continuous (dB α) :=
      ((polySubmodule_continuous (polySubmodule_hasDeriv_and_mem a (polyEigBasis N B (α e)).mem).2).comp
        (continuous_apply e)).mul
        (continuous_finset_prod _ fun e' _ =>
          (polySubmodule_continuous (polyEigBasis N B (α e')).mem).comp (continuous_apply e'))
    have hexp : (fun x : Cfg N M => star (evalMultiPolyDeriv e a v x) * evalMultiPolyDeriv e a v x) =
        fun x => ∑ α : Fin M → Fin (polyDim N B), ∑ β : Fin M → Fin (polyDim N B),
          (star (v.ofLp α) * v.ofLp β) * (star (dB α x) * dB β x) := by
      funext x
      unfold evalMultiPolyDeriv
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β _
      rw [star_mul]; dsimp [dB]; ring
    rw [hexp, integral_finset_sum]
    · rw [Complex.reCLM_apply]; congr 1
      apply Finset.sum_congr rfl; intro α _
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl; intro β _
        rw [integral_const_mul]; congr 1
        have hfac : (fun x : Cfg N M => star (dB α x) * dB β x) =
            fun x => ∏ e' : Fin M,
              if e' = e then
                star (sunAxisDeriv a (polyEigBasis N B (α e)).fn (x e')) *
                  sunAxisDeriv a (polyEigBasis N B (β e)).fn (x e')
              else
                star ((polyEigBasis N B (α e')).fn (x e')) * (polyEigBasis N B (β e')).fn (x e') := by
          funext x
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
          simp only [↓reduceIte]
          have hrest : ∏ e' ∈ Finset.univ.erase e,
              (if e' = e then
                star (sunAxisDeriv a (polyEigBasis N B (α e)).fn (x e')) *
                  sunAxisDeriv a (polyEigBasis N B (β e)).fn (x e')
              else
                star ((polyEigBasis N B (α e')).fn (x e')) * (polyEigBasis N B (β e')).fn (x e')) =
              star (∏ e' ∈ Finset.univ.erase e, (polyEigBasis N B (α e')).fn (x e')) *
                ∏ e' ∈ Finset.univ.erase e, (polyEigBasis N B (β e')).fn (x e') := by
            rw [star_prod, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro e' he'
            simp [Finset.ne_of_mem_erase he']
          rw [hrest]; dsimp only [dB]; rw [star_mul]; ring
        rw [hfac]
        unfold cfgHaar
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun (e' : Fin M) (u : SUN N) =>
            if e' = e then
              star (sunAxisDeriv a (polyEigBasis N B (α e)).fn u) *
                sunAxisDeriv a (polyEigBasis N B (β e)).fn u
            else
              star ((polyEigBasis N B (α e')).fn u) * (polyEigBasis N B (β e')).fn u)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
        simp only [↓reduceIte]
        have hother : ∏ e' ∈ Finset.univ.erase e,
            ∫ u : SUN N, (if e' = e then
              star (sunAxisDeriv a (polyEigBasis N B (α e)).fn u) *
                sunAxisDeriv a (polyEigBasis N B (β e)).fn u
            else
              star ((polyEigBasis N B (α e')).fn u) * (polyEigBasis N B (β e')).fn u) ∂sunHaar N =
            if ∀ e' ≠ e, α e' = β e' then 1 else 0 := by
          have hterm' (e' : Fin M) (he' : e' ∈ Finset.univ.erase e) :
              ∫ u : SUN N, (if e' = e then
                star (sunAxisDeriv a (polyEigBasis N B (α e)).fn u) *
                  sunAxisDeriv a (polyEigBasis N B (β e)).fn u
              else
                star ((polyEigBasis N B (α e')).fn u) * (polyEigBasis N B (β e')).fn u) ∂sunHaar N =
              if α e' = β e' then 1 else 0 := by
            simp only [Finset.ne_of_mem_erase he', ↓reduceIte]
            change ⟪polyEigBasis N B (α e'), polyEigBasis N B (β e')⟫_ℂ = _
            exact (orthonormal_iff_ite.mp (polyEigBasis N B).orthonormal) (α e') (β e')
          rw [Finset.prod_congr rfl hterm']
          by_cases hall : ∀ e' ≠ e, α e' = β e'
          · rw [ite_eq_left hall]
            exact Finset.prod_eq_one fun e' he' => ite_eq_left (hall e' (Finset.ne_of_mem_erase he'))
          · rw [ite_eq_right hall]
            push Not at hall
            obtain ⟨e', he', hne⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he', Finset.mem_univ _⟩) (ite_eq_right hne)
        rw [hother]
        by_cases hall : ∀ e' ≠ e, α e' = β e'
        · simp [poly_inner_eq, polyDerivLin]
        · simp [hall]
      · intro β _
        exact cintM (continuous_const.mul ((hdB_cont α).star.mul (hdB_cont β)))
    · intro α _
      exact cintM (continuous_finset_sum _ fun β _ =>
        continuous_const.mul ((hdB_cont α).star.mul (hdB_cont β)))
  simp_rw [hterm]
  rw [← Complex.re_sum, Finset.sum_comm]
  have hsum_eq : ∑ α : Fin M → Fin (polyDim N B), ∑ a : Axis N, ∑ β : Fin M → Fin (polyDim N B),
      (star (v.ofLp α) * v.ofLp β) *
        (if ∀ e' ≠ e, α e' = β e' then
          ⟪polyDerivLin B a (polyEigBasis N B (α e)), polyDerivLin B a (polyEigBasis N B (β e))⟫_ℂ
         else 0) =
      ∑ α : Fin M → Fin (polyDim N B), ((polyEigVal N B (α e) * ‖v.ofLp α‖ ^ 2 : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single α]
    · have htriv : ∀ e' : Fin M, e' ≠ e → α e' = α e' := fun _ _ => rfl
      rw [← Finset.mul_sum]
      have hsum_ite : (∑ a : Axis N, if ∀ e' ≠ e, α e' = α e' then
          ⟪polyDerivLin B a (polyEigBasis N B (α e)), polyDerivLin B a (polyEigBasis N B (α e))⟫_ℂ else 0) =
          ∑ a : Axis N, ⟪polyDerivLin B a (polyEigBasis N B (α e)), polyDerivLin B a (polyEigBasis N B (α e))⟫_ℂ :=
        Finset.sum_congr rfl fun a _ => ite_eq_left htriv
      rw [hsum_ite, ← polyCasimir_inner, polyEigVal_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K, (polyEigBasis N B).orthonormal.1 (α e)]
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro β _ hβα
      by_cases hall : ∀ e' ≠ e, α e' = β e'
      · have hne : α e ≠ β e := by
          intro heq; apply hβα; funext e'
          by_cases h : e' = e
          · subst h; exact heq.symm
          · exact (hall e' h).symm
        rw [← Finset.mul_sum]
        have hsum_ite : (∑ a : Axis N, if ∀ e' ≠ e, α e' = β e' then
            ⟪polyDerivLin B a (polyEigBasis N B (α e)), polyDerivLin B a (polyEigBasis N B (β e))⟫_ℂ else 0) =
            ∑ a : Axis N, ⟪polyDerivLin B a (polyEigBasis N B (α e)), polyDerivLin B a (polyEigBasis N B (β e))⟫_ℂ :=
          Finset.sum_congr rfl fun a _ => ite_eq_left hall
        rw [hsum_ite, ← polyCasimir_inner, polyEigVal_apply, inner_smul_right]
        have horth : ⟪polyEigBasis N B (α e), polyEigBasis N B (β e)⟫_ℂ = 0 :=
          (polyEigBasis N B).orthonormal.2 hne
        rw [horth, mul_zero, mul_zero]
      · simp [hall]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hsum_eq, Complex.re_sum]
  simp only [Complex.ofReal_re]

def multiShellOf {M B : ℕ} (α : Fin M → Fin (polyDim N B)) : Fin M → ℕ :=
  fun e => Nat.floor (Real.sqrt (polyEigVal N B (α e)))

def multiShellProj {M B : ℕ} (j : Fin M → ℕ) : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun α => if multiShellOf α = j then v.ofLp α else 0
      map_add' := fun u v => by ext α; by_cases h : multiShellOf α = j <;> simp [h]
      map_smul' := fun c v => by ext α; by_cases h : multiShellOf α = j <;> simp [h] }

private lemma shell_sum {M B : ℕ} {ι : Type} (s : Finset ι) (F : ι → MultiPolySpace N M B)
    (b : Fin M → Fin (polyDim N B)) :
    (∑ j ∈ s, F j).ofLp b = ∑ j ∈ s, (F j).ofLp b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, ← ih]
    rfl

theorem weighted_shell_apply {M B : ℕ} (s : Finset (Fin M → ℕ)) (w : (Fin M → ℕ) → ℝ)
    (φ : MultiPolySpace N M B) (b : Fin M → Fin (polyDim N B)) :
    ((∑ j ∈ s, (w j : ℂ) • multiShellProj j) φ).ofLp b =
      if multiShellOf b ∈ s then (w (multiShellOf b) : ℂ) * φ.ofLp b else 0 := by
  rw [clm_sum_apply, shell_sum]
  change (∑ j ∈ s, (w j : ℂ) * (if multiShellOf b = j then φ.ofLp b else 0)) = _
  by_cases h : multiShellOf b ∈ s
  · rw [sum_eq_single_of_mem (multiShellOf b) h]
    · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j hj => by
      have hn : multiShellOf b ≠ j := by rintro rfl; contradiction
      simp [hn]

def multiKinOp {M B : ℕ} (coeff : ℝ) (e : Fin M) : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun α => ((coeff * polyEigVal N B (α e) : ℝ) : ℂ) * v.ofLp α
      map_add' := fun u v => by ext α; simp [mul_add]
      map_smul' := fun c v => by ext α; simp; ring }

def multiPotOp {M B : ℕ} (W : Cfg N M → ℝ) (hW : Continuous W) :
    MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun β =>
        ∫ x : Cfg N M, (W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly v x ∂cfgHaar N M
      map_add' := fun u v => by
        ext β
        have hadd : (fun x : Cfg N M => (W x : ℂ) * star (basisProd (N := N) β x) *
            evalMultiPoly (u + v) x) =
            fun x => (W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly u x +
              (W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly v x := by
          funext x; unfold evalMultiPoly; simp [add_mul, Finset.sum_add_distrib, mul_add]
        change ∫ x : Cfg N M, (W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly (u + v) x ∂cfgHaar N M = _
        rw [hadd]
        exact integral_add
          (cintM (((Complex.continuous_ofReal.comp hW).mul (continuous_basisProd β).star).mul (continuous_evalMultiPoly u)))
          (cintM (((Complex.continuous_ofReal.comp hW).mul (continuous_basisProd β).star).mul (continuous_evalMultiPoly v)))
      map_smul' := fun c v => by
        ext β
        have hsmul : (fun x : Cfg N M => (W x : ℂ) * star (basisProd (N := N) β x) *
            evalMultiPoly (c • v) x) =
            fun x => c * ((W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly v x) := by
          funext x; unfold evalMultiPoly; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _; ring
        change ∫ x : Cfg N M, (W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly (c • v) x ∂cfgHaar N M = _
        rw [hsmul, integral_const_mul]; rfl }

theorem multiPotOp_inner {M B : ℕ} (W : Cfg N M → ℝ) (hW : Continuous W)
    (u v : MultiPolySpace N M B) :
    ⟪u, multiPotOp W hW v⟫_ℂ =
      ∫ x : Cfg N M, (W x : ℂ) * star (evalMultiPoly u x) * evalMultiPoly v x ∂cfgHaar N M := by
  rw [PiLp.inner_apply]
  have hterm (β : Fin M → Fin (polyDim N B)) :
      ⟪u.ofLp β, (multiPotOp W hW v).ofLp β⟫_ℂ =
        ∫ x : Cfg N M, star (u.ofLp β) * ((W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly v x)
          ∂cfgHaar N M := by
    change (∫ x : Cfg N M, (W x : ℂ) * star (basisProd (N := N) β x) * evalMultiPoly v x ∂cfgHaar N M) *
        star (u.ofLp β) = _
    rw [mul_comm, ← integral_const_mul]
  simp_rw [hterm]
  rw [← integral_finset_sum]
  · congr 1; funext x
    unfold evalMultiPoly
    simp only [star_sum, Finset.mul_sum, Finset.sum_mul, star_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro β _
    apply Finset.sum_congr rfl; intro α _
    ring
  · intro β _
    exact cintM (continuous_const.mul
      (((Complex.continuous_ofReal.comp hW).mul (continuous_basisProd β).star).mul (continuous_evalMultiPoly v)))

theorem multiPotOp_sa {M B : ℕ} (W : Cfg N M → ℝ) (hW : Continuous W) :
    IsSelfAdjoint (multiPotOp (N := N) (M := M) (B := B) W hW) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪multiPotOp W hW u, v⟫_ℂ = ⟪u, multiPotOp W hW v⟫_ℂ
  rw [← inner_conj_symm (multiPotOp W hW u) v]
  change star ⟪v, multiPotOp W hW u⟫_ℂ = ⟪u, multiPotOp W hW v⟫_ℂ
  rw [multiPotOp_inner, multiPotOp_inner]
  have hconj := Complex.conjCLE.integral_comp_comm (μ := cfgHaar N M)
    (fun x : Cfg N M => (W x : ℂ) * star (evalMultiPoly v x) * evalMultiPoly u x)
  simp only [Complex.conjCLE_apply, ← Complex.star_def] at hconj
  rw [← hconj]
  congr 1; funext x
  rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]; ring

theorem multiPotOp_norm_le {M B : ℕ} (W : Cfg N M → ℝ) (hW : Continuous W)
    {C : ℝ} (hC : 0 ≤ C) (hW_le : ∀ x, |W x| ≤ C) :
    ‖multiPotOp (N := N) (M := M) (B := B) W hW‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  by_cases hv0 : multiPotOp W hW v = 0
  · rw [hv0, norm_zero]; exact mul_nonneg hC (norm_nonneg _)
  · have hpos : 0 < ‖multiPotOp W hW v‖ := norm_pos_iff.mpr hv0
    have hsq : ‖multiPotOp W hW v‖ ^ 2 ≤ C * ‖multiPotOp W hW v‖ * ‖v‖ := by
      have h1 : ‖multiPotOp W hW v‖ ^ 2 =
          (∫ x : Cfg N M, (W x : ℂ) * star (evalMultiPoly (multiPotOp W hW v) x) *
            evalMultiPoly v x ∂cfgHaar N M).re := by
        rw [← multiPotOp_inner W hW (multiPotOp W hW v) v, inner_self_re_eq_norm_sq]
      rw [h1]
      calc
        (∫ x : Cfg N M, (W x : ℂ) * star (evalMultiPoly (multiPotOp W hW v) x) *
            evalMultiPoly v x ∂cfgHaar N M).re
            ≤ ‖∫ x : Cfg N M, (W x : ℂ) * star (evalMultiPoly (multiPotOp W hW v) x) *
                evalMultiPoly v x ∂cfgHaar N M‖ := Complex.re_le_norm _
        _ ≤ ∫ x : Cfg N M, ‖(W x : ℂ) * star (evalMultiPoly (multiPotOp W hW v) x) *
              evalMultiPoly v x‖ ∂cfgHaar N M := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Cfg N M, C * (‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖) ∂cfgHaar N M := by
            refine integral_mono
              (cintM ((((Complex.continuous_ofReal.comp hW).mul
                (continuous_evalMultiPoly (multiPotOp W hW v)).star).mul (continuous_evalMultiPoly v)).norm))
              (cintM (continuous_const.mul ((continuous_evalMultiPoly (multiPotOp W hW v)).norm.mul
                (continuous_evalMultiPoly v).norm))) (fun x => ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_assoc]
            exact mul_le_mul_of_nonneg_right (hW_le x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = C * ∫ x : Cfg N M, ‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖ ∂cfgHaar N M :=
            integral_const_mul _ _
        _ ≤ C * (‖multiPotOp W hW v‖ * ‖v‖) := by
            apply mul_le_mul_of_nonneg_left _ hC
            have hcs : (∫ x : Cfg N M, ‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖ ∂cfgHaar N M) ^ 2 ≤
                (∫ x : Cfg N M, ‖evalMultiPoly (multiPotOp W hW v) x‖ ^ 2 ∂cfgHaar N M) *
                (∫ x : Cfg N M, ‖evalMultiPoly v x‖ ^ 2 ∂cfgHaar N M) := by
              set A := ∫ x : Cfg N M, ‖evalMultiPoly (multiPotOp W hW v) x‖ ^ 2 ∂cfgHaar N M
              set B' := ∫ x : Cfg N M, ‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖ ∂cfgHaar N M
              set C' := ∫ x : Cfg N M, ‖evalMultiPoly v x‖ ^ 2 ∂cfgHaar N M
              have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * B' + C' := by
                have h0 : 0 ≤ ∫ x : Cfg N M, (t * ‖evalMultiPoly (multiPotOp W hW v) x‖ + ‖evalMultiPoly v x‖) ^ 2 ∂cfgHaar N M :=
                  integral_nonneg fun _ => sq_nonneg _
                have hexp : (fun x : Cfg N M => (t * ‖evalMultiPoly (multiPotOp W hW v) x‖ + ‖evalMultiPoly v x‖) ^ 2) =
                    fun x => (t ^ 2 * ‖evalMultiPoly (multiPotOp W hW v) x‖ ^ 2 +
                      2 * t * (‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖)) + ‖evalMultiPoly v x‖ ^ 2 := by
                  funext x; ring
                have hi1 : Integrable (fun x : Cfg N M => t ^ 2 * ‖evalMultiPoly (multiPotOp W hW v) x‖ ^ 2) (cfgHaar N M) :=
                  cintM (continuous_const.mul ((continuous_evalMultiPoly _).norm.pow 2))
                have hi2 : Integrable (fun x : Cfg N M => 2 * t * (‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖)) (cfgHaar N M) :=
                  cintM (continuous_const.mul ((continuous_evalMultiPoly _).norm.mul (continuous_evalMultiPoly _).norm))
                have hi12 : Integrable (fun x : Cfg N M => t ^ 2 * ‖evalMultiPoly (multiPotOp W hW v) x‖ ^ 2 +
                    2 * t * (‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖)) (cfgHaar N M) := hi1.add hi2
                have hi3 : Integrable (fun x : Cfg N M => ‖evalMultiPoly v x‖ ^ 2) (cfgHaar N M) :=
                  cintM ((continuous_evalMultiPoly _).norm.pow 2)
                rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2,
                  integral_const_mul, integral_const_mul] at h0
                exact h0
              have hApos : 0 < A := by rw [show A = ‖multiPotOp W hW v‖ ^ 2 from evalMultiPoly_norm_sq _]; positivity
              have hq := hquad (-B' / A)
              have hc : (-B' / A) ^ 2 * A + 2 * (-B' / A) * B' + C' = C' - B' ^ 2 / A := by
                field_simp [hApos.ne']; ring
              rw [hc] at hq
              have : B' ^ 2 / A ≤ C' := by linarith
              rwa [div_le_iff₀ hApos, mul_comm] at this
            rw [evalMultiPoly_norm_sq, evalMultiPoly_norm_sq] at hcs
            have hnn : 0 ≤ ∫ x : Cfg N M, ‖evalMultiPoly (multiPotOp W hW v) x‖ * ‖evalMultiPoly v x‖ ∂cfgHaar N M :=
              integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
            nlinarith [mul_nonneg (norm_nonneg (multiPotOp W hW v)) (norm_nonneg v)]
        _ = C * ‖multiPotOp W hW v‖ * ‖v‖ := by ring
    nlinarith

private theorem wordHol_matrix_band {M B : ℕ} (w : List (SignedLink M))
    (hw : (w.map SignedLink.link).Nodup)
    (α β : Fin M → Fin (polyDim N B)) (i j : Fin N)
    (hne : ∫ x : Cfg N M, (wordHol w x).val i j *
      star (basisProd (N := N) β x) * basisProd (N := N) α x ∂cfgHaar N M ≠ 0) :
    (∀ e : Fin M, e ∈ w.map SignedLink.link →
      |(multiShellOf α e : ℝ) - (multiShellOf β e : ℝ)| ≤ (N : ℝ)) ∧
    (∀ e : Fin M, e ∉ w.map SignedLink.link → α e = β e) := by
  have hshift_nat : ∀ a b : Fin (polyDim N B),
      |Real.sqrt (polyEigVal N B a) - Real.sqrt (polyEigVal N B b)| ≤ Real.sqrt (fundamentalCasimir N) →
      |((Nat.floor (Real.sqrt (polyEigVal N B a)) : ℕ) : ℝ) -
        ((Nat.floor (Real.sqrt (polyEigVal N B b)) : ℕ) : ℝ)| ≤ (N : ℝ) := by
    intro a b hdiff
    have hfc_lt : Real.sqrt (fundamentalCasimir N) < (N : ℝ) := by
      have hN2 : 2 ≤ N := Fact.out
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [Real.sqrt_lt' hNpos]
      unfold fundamentalCasimir
      rw [div_lt_iff₀ hNpos]
      have hcast : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
        have h1 : 1 ≤ N ^ 2 := by nlinarith
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [hcast]
      have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith
    have ha1 := Nat.floor_le (Real.sqrt_nonneg (polyEigVal N B a))
    have ha2 := Nat.lt_floor_add_one (Real.sqrt (polyEigVal N B a))
    have hb1 := Nat.floor_le (Real.sqrt_nonneg (polyEigVal N B b))
    have hb2 := Nat.lt_floor_add_one (Real.sqrt (polyEigVal N B b))
    have hlt_plus1 : |((Nat.floor (Real.sqrt (polyEigVal N B a)) : ℕ) : ℝ) -
        ((Nat.floor (Real.sqrt (polyEigVal N B b)) : ℕ) : ℝ)| < (N : ℝ) + 1 := by
      rw [abs_lt]; constructor <;> linarith [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2]
    set fa := Nat.floor (Real.sqrt (polyEigVal N B a))
    set fb := Nat.floor (Real.sqrt (polyEigVal N B b))
    by_cases hle : fa ≤ fb
    · have hleR : (fa : ℝ) ≤ (fb : ℝ) := by exact_mod_cast hle
      have hlt_nat : fb - fa < N + 1 := by
        have h1 : (fb : ℝ) - (fa : ℝ) < (N : ℝ) + 1 := by linarith [(abs_lt.mp hlt_plus1).1]
        have hcast : ((fb - fa : ℕ) : ℝ) = (fb : ℝ) - (fa : ℝ) := Nat.cast_sub hle
        rw [← hcast] at h1
        exact_mod_cast h1
      have hle_nat : fb - fa ≤ N := Nat.lt_succ_iff.mp hlt_nat
      have hcast : ((fb - fa : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_nat
      rw [Nat.cast_sub hle] at hcast
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hlt' : fb ≤ fa := Nat.le_of_not_ge hle
      have hlt'R : (fb : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hlt'
      have hlt_nat : fa - fb < N + 1 := by
        have h1 : (fa : ℝ) - (fb : ℝ) < (N : ℝ) + 1 := (abs_lt.mp hlt_plus1).2
        have hcast : ((fa - fb : ℕ) : ℝ) = (fa : ℝ) - (fb : ℝ) := Nat.cast_sub hlt'
        rw [← hcast] at h1
        exact_mod_cast h1
      have hle_nat : fa - fb ≤ N := Nat.lt_succ_iff.mp hlt_nat
      have hcast : ((fa - fb : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_nat
      rw [Nat.cast_sub hlt'] at hcast
      rw [abs_of_nonneg (by linarith)]; linarith
  have hfactor : ∀ (w' : List (SignedLink M)), (w'.map SignedLink.link).Nodup →
      ∀ (α0 : Fin M → Fin (polyDim N B)) (i' j' : Fin N),
        (∫ x : Cfg N M, (wordHol w' x).val i' j' *
          star (basisProd (N := N) β x) * basisProd (N := N) α0 x ∂cfgHaar N M ≠ 0) →
        (∀ e : Fin M, e ∈ w'.map SignedLink.link →
          ∃ g : GenIdx N, ∫ u : SUN N, star ((polyEigBasis N B (β e)).fn u) *
            (sunGen N g u * (polyEigBasis N B (α0 e)).fn u) ∂sunHaar N ≠ 0) ∧
        (∀ e : Fin M, e ∉ w'.map SignedLink.link → α0 e = β e) := by
    intro w'
    induction w' with
    | nil =>
      intro _ α0 i' j' hne'
      simp only [List.map_nil, List.not_mem_nil, false_implies, implies_true, true_and]
      have h1 : (∫ x : Cfg N M, (1 : Mat N) i' j' *
          star (basisProd (N := N) β x) * basisProd (N := N) α0 x ∂cfgHaar N M) ≠ 0 := hne'
      have hrew : (fun x : Cfg N M => (1 : Mat N) i' j' * star (basisProd (N := N) β x) * basisProd (N := N) α0 x) =
          fun x => (1 : Mat N) i' j' * (star (basisProd (N := N) β x) * basisProd (N := N) α0 x) := by
        funext x; ring
      rw [hrew, integral_const_mul, basisProd_orthonormal] at h1
      have hba : β = α0 := by
        by_contra h; simp [h] at h1
      intro e _; exact congrFun hba.symm e
    | cons s ws ih =>
      intro hnd α0 i' j' hne'
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hs_not, hws_nd⟩ := hnd
      have hstep (x : Cfg N M) :
          (wordHol (s :: ws) x).val i' j' =
            ∑ k : Fin N, (s.eval x).val i' k * (wordHol ws x).val k j' := by
        simp [wordHol, Matrix.mul_apply]
      simp_rw [hstep, Finset.sum_mul] at hne'
      have hs_cont : Continuous (fun x : Cfg N M => s.eval x) := by
        unfold SignedLink.eval
        cases s.inverse
        · exact continuous_apply s.link
        · exact (continuous_apply s.link).inv
      have hki (k : Fin N) : Integrable (fun x : Cfg N M => (s.eval x).val i' k * (wordHol ws x).val k j' *
          star (basisProd (N := N) β x) * basisProd (N := N) α0 x) (cfgHaar N M) :=
        cintM (((((continuous_entry_c i' k).comp hs_cont).mul
          ((continuous_entry_c k j').comp (continuous_wordHol ws))).mul
          (continuous_basisProd β).star).mul (continuous_basisProd α0))
      rw [integral_finset_sum Finset.univ fun k _ => hki k] at hne'
      have hex_k : ∃ k : Fin N, ∫ x : Cfg N M, (s.eval x).val i' k * (wordHol ws x).val k j' *
          star (basisProd (N := N) β x) * basisProd (N := N) α0 x ∂cfgHaar N M ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne'; exact Finset.sum_eq_zero fun k _ => hall k
      obtain ⟨k, hk_ne⟩ := hex_k
      let g_s : GenIdx N := if s.inverse then (true, k, i') else (false, i', k)
      have hs_eq (u : SUN N) : (if s.inverse then (u⁻¹).val i' k else u.val i' k) = sunGen N g_s u := by
        cases hinv : s.inverse
        · simp [g_s, hinv, sunGen]
        · simp [g_s, hinv, sunGen]; rfl
      have hpeel : ∫ x : Cfg N M, (s.eval x).val i' k * (wordHol ws x).val k j' *
          star (basisProd (N := N) β x) * basisProd (N := N) α0 x ∂cfgHaar N M =
          (∫ u : SUN N, star ((polyEigBasis N B (β s.link)).fn u) *
            (sunGen N g_s u * (polyEigBasis N B (α0 s.link)).fn u) ∂sunHaar N) *
          (∫ y : CompCfg N M {s.link}, (wordHol ws (mergeCfg {s.link} (fun _ => 1) y)).val k j' *
            (∏ e' ∈ Finset.univ.erase s.link,
              star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) *
              (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) ∂compHaar N M {s.link}) := by
        have hc_f : Continuous (fun x : Cfg N M => (s.eval x).val i' k * (wordHol ws x).val k j' *
            star (basisProd (N := N) β x) * basisProd (N := N) α0 x) :=
          ((((continuous_entry_c i' k).comp hs_cont).mul
            ((continuous_entry_c k j').comp (continuous_wordHol ws))).mul (continuous_basisProd β).star).mul
            (continuous_basisProd α0)
        rw [integral_cfg_split {s.link} hc_f]
        have hws_indep (u : SubCfg N M {s.link}) (y : CompCfg N M {s.link}) :
            wordHol ws (mergeCfg {s.link} u y) = wordHol ws (mergeCfg {s.link} (fun _ => 1) y) := by
          have hgen : ∀ (l : List (SignedLink M)), s.link ∉ l.map SignedLink.link →
              wordHol l (mergeCfg {s.link} u y) = wordHol l (mergeCfg {s.link} (fun _ => 1) y) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons r rs ihr =>
              rw [List.map_cons, List.mem_cons, not_or] at hl
              have hnot : r.link ∉ ({s.link} : Finset (Fin M)) := by simpa using Ne.symm hl.1
              have hr : r.eval (mergeCfg {s.link} u y) = r.eval (mergeCfg {s.link} (fun _ => 1) y) := by
                unfold SignedLink.eval
                simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
              unfold wordHol at ihr ⊢
              simp only [List.foldr_cons, hr, ihr hl.2]
          exact hgen ws hs_not
        have hpt (u : SubCfg N M {s.link}) (y : CompCfg N M {s.link}) :
            (s.eval (mergeCfg {s.link} u y)).val i' k * (wordHol ws (mergeCfg {s.link} u y)).val k j' *
              star (basisProd (N := N) β (mergeCfg {s.link} u y)) * basisProd (N := N) α0 (mergeCfg {s.link} u y) =
            (star ((polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩)) *
              (sunGen N g_s (u ⟨s.link, Finset.mem_singleton_self _⟩) *
                (polyEigBasis N B (α0 s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩))) *
            ((wordHol ws (mergeCfg {s.link} (fun _ => 1) y)).val k j' *
              ∏ e' ∈ Finset.univ.erase s.link,
                star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) *
                (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) := by
          rw [hws_indep u y]
          have hse : (s.eval (mergeCfg {s.link} u y)).val i' k =
              sunGen N g_s (u ⟨s.link, Finset.mem_singleton_self _⟩) := by
            unfold SignedLink.eval
            have hm : mergeCfg {s.link} u y s.link = u ⟨s.link, Finset.mem_singleton_self _⟩ := by
              simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply]
            rw [hm]; cases hinv : s.inverse
            · simpa [hinv] using hs_eq (u ⟨s.link, Finset.mem_singleton_self _⟩)
            · simpa [hinv] using hs_eq (u ⟨s.link, Finset.mem_singleton_self _⟩)
          rw [hse]
          have hbp (γ : Fin M → Fin (polyDim N B)) :
              basisProd (N := N) γ (mergeCfg {s.link} u y) =
                (polyEigBasis N B (γ s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩) *
                ∏ e' ∈ Finset.univ.erase s.link, (polyEigBasis N B (γ e')).fn (mergeCfg {s.link} (fun _ => 1) y e') := by
            unfold basisProd
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s.link)]
            congr 1
            · simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply]
            · apply Finset.prod_congr rfl; intro e' he'
              have hnot : e' ∉ ({s.link} : Finset (Fin M)) := by simpa using Finset.ne_of_mem_erase he'
              simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
          have hprod : (∏ e' ∈ Finset.univ.erase s.link,
                star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e'))) *
              (∏ e' ∈ Finset.univ.erase s.link,
                (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) =
              ∏ e' ∈ Finset.univ.erase s.link,
                star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) *
                (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e') :=
            (Finset.prod_mul_distrib).symm
          rw [hbp β, hbp α0, star_mul, star_prod, ← hprod]
          ring
        simp_rw [hpt, integral_const_mul, integral_mul_const]
        congr 1
        let e1 : SubCfg N M {s.link} ≃ᵐ SUN N :=
          MeasurableEquiv.piUnique (fun _ : {x : Fin M // x ∈ ({s.link} : Finset (Fin M))} => SUN N)
        have hmp1 : MeasurePreserving e1 (subHaar N M {s.link}) (sunHaar N) := by
          unfold subHaar; exact MeasureTheory.measurePreserving_piUnique (fun _ => sunHaar N)
        exact hmp1.integral_comp' (g := fun w : SUN N =>
          star ((polyEigBasis N B (β s.link)).fn w) * (sunGen N g_s w * (polyEigBasis N B (α0 s.link)).fn w))
      rw [hpeel] at hk_ne
      have hfac1_ne : ∫ u : SUN N, star ((polyEigBasis N B (β s.link)).fn u) *
          (sunGen N g_s u * (polyEigBasis N B (α0 s.link)).fn u) ∂sunHaar N ≠ 0 :=
        left_ne_zero_of_mul hk_ne
      have hfac2_ne : ∫ y : CompCfg N M {s.link}, (wordHol ws (mergeCfg {s.link} (fun _ => 1) y)).val k j' *
          (∏ e' ∈ Finset.univ.erase s.link,
            star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) *
            (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) ∂compHaar N M {s.link} ≠ 0 :=
        right_ne_zero_of_mul hk_ne
      let α' : Fin M → Fin (polyDim N B) := Function.update α0 s.link (β s.link)
      have hws_ne : ∫ x : Cfg N M, (wordHol ws x).val k j' *
          star (basisProd (N := N) β x) * basisProd (N := N) α' x ∂cfgHaar N M ≠ 0 := by
        have hc2 : Continuous (fun x : Cfg N M => (wordHol ws x).val k j' *
            star (basisProd (N := N) β x) * basisProd (N := N) α' x) :=
          (((continuous_entry_c k j').comp (continuous_wordHol ws)).mul (continuous_basisProd β).star).mul
            (continuous_basisProd α')
        rw [integral_cfg_split {s.link} hc2]
        have hws_indep (u : SubCfg N M {s.link}) (y : CompCfg N M {s.link}) :
            wordHol ws (mergeCfg {s.link} u y) = wordHol ws (mergeCfg {s.link} (fun _ => 1) y) := by
          have hgen : ∀ (l : List (SignedLink M)), s.link ∉ l.map SignedLink.link →
              wordHol l (mergeCfg {s.link} u y) = wordHol l (mergeCfg {s.link} (fun _ => 1) y) := by
            intro l hl; induction l with
            | nil => rfl
            | cons r rs ihr =>
              rw [List.map_cons, List.mem_cons, not_or] at hl
              have hnot : r.link ∉ ({s.link} : Finset (Fin M)) := by simpa using Ne.symm hl.1
              have hr : r.eval (mergeCfg {s.link} u y) = r.eval (mergeCfg {s.link} (fun _ => 1) y) := by
                unfold SignedLink.eval; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
              unfold wordHol at ihr ⊢
              simp only [List.foldr_cons, hr, ihr hl.2]
          exact hgen ws hs_not
        have hpt2 (u : SubCfg N M {s.link}) (y : CompCfg N M {s.link}) :
            (wordHol ws (mergeCfg {s.link} u y)).val k j' *
              star (basisProd (N := N) β (mergeCfg {s.link} u y)) * basisProd (N := N) α' (mergeCfg {s.link} u y) =
            (star ((polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩)) *
              (polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩)) *
            ((wordHol ws (mergeCfg {s.link} (fun _ => 1) y)).val k j' *
              ∏ e' ∈ Finset.univ.erase s.link,
                star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) *
                (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) := by
          rw [hws_indep u y]
          have hbp1 : basisProd (N := N) β (mergeCfg {s.link} u y) =
              (polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩) *
              ∏ e' ∈ Finset.univ.erase s.link, (polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e') := by
            unfold basisProd
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s.link)]
            congr 1
            · simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply]
            · apply Finset.prod_congr rfl; intro e' he'
              have hnot : e' ∉ ({s.link} : Finset (Fin M)) := by simpa using Finset.ne_of_mem_erase he'
              simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
          have hbp2 : basisProd (N := N) α' (mergeCfg {s.link} u y) =
              (polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩) *
              ∏ e' ∈ Finset.univ.erase s.link, (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e') := by
            unfold basisProd
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s.link)]
            congr 1
            · simp [α', mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply]
            · apply Finset.prod_congr rfl; intro e' he'
              have hnot : e' ∉ ({s.link} : Finset (Fin M)) := by simpa using Finset.ne_of_mem_erase he'
              simp [α', Function.update_of_ne (Finset.ne_of_mem_erase he'),
                mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
          have hprod : (∏ e' ∈ Finset.univ.erase s.link,
                star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e'))) *
              (∏ e' ∈ Finset.univ.erase s.link,
                (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) =
              ∏ e' ∈ Finset.univ.erase s.link,
                star ((polyEigBasis N B (β e')).fn (mergeCfg {s.link} (fun _ => 1) y e')) *
                (polyEigBasis N B (α0 e')).fn (mergeCfg {s.link} (fun _ => 1) y e') :=
            (Finset.prod_mul_distrib).symm
          rw [hbp1, hbp2, star_mul, star_prod, ← hprod]; ring
        simp_rw [hpt2, integral_const_mul, integral_mul_const]
        let e1 : SubCfg N M {s.link} ≃ᵐ SUN N :=
          MeasurableEquiv.piUnique (fun _ : {x : Fin M // x ∈ ({s.link} : Finset (Fin M))} => SUN N)
        have hmp1 : MeasurePreserving e1 (subHaar N M {s.link}) (sunHaar N) := by
          unfold subHaar; exact MeasureTheory.measurePreserving_piUnique (fun _ => sunHaar N)
        have hone : ∫ u : SubCfg N M {s.link},
            star ((polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩)) *
            (polyEigBasis N B (β s.link)).fn (u ⟨s.link, Finset.mem_singleton_self _⟩) ∂subHaar N M {s.link} = 1 := by
          have heq := hmp1.integral_comp' (g := fun w : SUN N =>
            star ((polyEigBasis N B (β s.link)).fn w) * (polyEigBasis N B (β s.link)).fn w)
          change ∫ u : SubCfg N M {s.link},
            star ((polyEigBasis N B (β s.link)).fn (e1 u)) *
            (polyEigBasis N B (β s.link)).fn (e1 u) ∂subHaar N M {s.link} = 1
          rw [heq]
          change ⟪polyEigBasis N B (β s.link), polyEigBasis N B (β s.link)⟫_ℂ = 1
          rw [inner_self_eq_norm_sq_to_K, (polyEigBasis N B).orthonormal.1 (β s.link)]; simp
        rw [hone, one_mul]
        exact hfac2_ne
      have hws_res := ih hws_nd α' k j' hws_ne
      constructor
      · intro e he
        rw [List.map_cons, List.mem_cons] at he
        rcases he with rfl | hmem
        · exact ⟨g_s, hfac1_ne⟩
        · have hne_e : e ≠ s.link := fun heq => hs_not (heq ▸ hmem)
          obtain ⟨g', hg'⟩ := hws_res.1 e hmem
          have hαe : α' e = α0 e := Function.update_of_ne hne_e _ _
          rw [hαe] at hg'
          exact ⟨g', hg'⟩
      · intro e he
        rw [List.map_cons, List.mem_cons, not_or] at he
        have hαe : α' e = α0 e := Function.update_of_ne he.1 _ _
        rw [← hαe]
        exact hws_res.2 e he.2
  obtain ⟨hin, hout⟩ := hfactor w hw α i j hne
  refine ⟨fun e he => ?_, hout⟩
  obtain ⟨g, hg⟩ := hin e he
  have hdiff := casimir_tensor_shift_bound (polyEigVal_apply B (α e)) (polyEigVal_apply B (β e)) g hg
  rw [abs_sub_comm] at hdiff
  exact hshift_nat (α e) (β e) hdiff

theorem wordDeficit_op_band {M B : ℕ} (w : List (SignedLink M)) (hw : (w.map SignedLink.link).Nodup)
    (supp : Finset (Fin M)) (hsupp : ∀ e, e ∈ w.map SignedLink.link → e ∈ supp)
    (j j' : Fin M → ℕ) (v : MultiPolySpace N M B) :
    let W : Cfg N M → ℝ := fun x => 1 - normTrace (wordHol w x)
    have hW : Continuous W := continuous_const.sub (continuous_normTrace.comp (continuous_wordHol w))
    multiShellProj j' (multiPotOp W hW (multiShellProj j v)) ≠ 0 →
      (∀ e ∈ supp, |(j e : ℝ) - (j' e : ℝ)| ≤ (N : ℝ)) ∧ (∀ e ∉ supp, j e = j' e) := by
  intro W hW hne
  have hex : ∃ β : Fin M → Fin (polyDim N B),
      (multiShellProj j' (multiPotOp W hW (multiShellProj j v))).ofLp β ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext β; exact hall β
  obtain ⟨β, hβ_ne⟩ := hex
  have hβ_sh : multiShellOf β = j' := by
    by_contra hne'; apply hβ_ne
    change (if multiShellOf β = j' then _ else 0) ≠ 0 at hβ_ne
    simp [hne'] at hβ_ne
  have hpot_ne : (multiPotOp W hW (multiShellProj j v)).ofLp β ≠ 0 := by
    intro h0; apply hβ_ne
    change (if multiShellOf β = j' then (multiPotOp W hW (multiShellProj j v)).ofLp β else 0) = 0
    simp [hβ_sh, h0]
  have hex_α : ∃ α : Fin M → Fin (polyDim N B), multiShellOf α = j ∧
      ∫ x : Cfg N M, (W x : ℂ) * star (basisProd (N := N) β x) * basisProd (N := N) α x ∂cfgHaar N M ≠ 0 := by
    by_contra hall; push Not at hall
    apply hpot_ne
    change ∫ x : Cfg N M, (W x : ℂ) * star (basisProd (N := N) β x) *
        evalMultiPoly (multiShellProj j v) x ∂cfgHaar N M = 0
    have hrew : (fun x : Cfg N M => (W x : ℂ) * star (basisProd (N := N) β x) *
        evalMultiPoly (multiShellProj j v) x) =
        fun x => ∑ α : Fin M → Fin (polyDim N B), (multiShellProj j v).ofLp α *
          ((W x : ℂ) * star (basisProd (N := N) β x) * basisProd (N := N) α x) := by
      funext x; unfold evalMultiPoly; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _; ring
    rw [hrew, integral_finset_sum]
    · apply Finset.sum_eq_zero; intro α _
      rw [integral_const_mul]
      by_cases hα : multiShellOf α = j
      · rw [hall α hα, mul_zero]
      · have h0 : (multiShellProj j v).ofLp α = 0 := by
          change (if multiShellOf α = j then v.ofLp α else 0) = 0; simp [hα]
        rw [h0, zero_mul]
    · intro α _
      exact cintM (continuous_const.mul (((Complex.continuous_ofReal.comp hW).mul (continuous_basisProd β).star).mul (continuous_basisProd α)))
  obtain ⟨α, hα_sh, hmat_ne⟩ := hex_α
  by_cases hab : α = β
  · subst hab
    have hj_eq : j = j' := hα_sh.symm.trans hβ_sh
    subst hj_eq
    exact ⟨fun e _ => by simp, fun e _ => rfl⟩
  · have htr_ne : ∫ x : Cfg N M, ((normTrace (wordHol w x) : ℝ) : ℂ) *
        star (basisProd (N := N) β x) * basisProd (N := N) α x ∂cfgHaar N M ≠ 0 := by
      intro hz
      apply hmat_ne
      have hrew : (fun x : Cfg N M => (W x : ℂ) * star (basisProd (N := N) β x) * basisProd (N := N) α x) =
          fun x => star (basisProd (N := N) β x) * basisProd (N := N) α x -
            ((normTrace (wordHol w x) : ℝ) : ℂ) * star (basisProd (N := N) β x) * basisProd (N := N) α x := by
        funext x; dsimp [W]; push_cast; ring
      have hi1 : Integrable (fun x : Cfg N M => star (basisProd (N := N) β x) * basisProd (N := N) α x) (cfgHaar N M) :=
        cintM ((continuous_basisProd β).star.mul (continuous_basisProd α))
      have hi2 : Integrable (fun x : Cfg N M => ((normTrace (wordHol w x) : ℝ) : ℂ) *
          star (basisProd (N := N) β x) * basisProd (N := N) α x) (cfgHaar N M) :=
        cintM (((Complex.continuous_ofReal.comp (continuous_normTrace.comp (continuous_wordHol w))).mul
          (continuous_basisProd β).star).mul (continuous_basisProd α))
      rw [hrew, integral_sub hi1 hi2, hz, sub_zero, basisProd_orthonormal]
      simp [Ne.symm hab]
    have hdiag_ne : ∃ i : Fin N,
        (∫ x : Cfg N M, (wordHol w x).val i i * star (basisProd (N := N) β x) * basisProd (N := N) α x ∂cfgHaar N M ≠ 0) ∨
        (∫ x : Cfg N M, star ((wordHol w x).val i i) * star (basisProd (N := N) β x) * basisProd (N := N) α x ∂cfgHaar N M ≠ 0) := by
      by_contra hall; push Not at hall
      apply htr_ne
      have hrew : (fun x : Cfg N M => ((normTrace (wordHol w x) : ℝ) : ℂ) *
          star (basisProd (N := N) β x) * basisProd (N := N) α x) =
          fun x => (1 / (2 * (N : ℂ))) * ∑ i : Fin N,
            ((wordHol w x).val i i * star (basisProd (N := N) β x) * basisProd (N := N) α x +
             star ((wordHol w x).val i i) * star (basisProd (N := N) β x) * basisProd (N := N) α x) := by
        funext x
        have hre : ((normTrace (wordHol w x) : ℝ) : ℂ) =
            (1 / (2 * (N : ℂ))) * ∑ i : Fin N, ((wordHol w x).val i i + star ((wordHol w x).val i i)) := by
          unfold normTrace
          have hsum_re : ((∑ i : Fin N, ((wordHol w x).val i i).re : ℝ) : ℂ) =
              (1 / 2 : ℂ) * ∑ i : Fin N, ((wordHol w x).val i i + star ((wordHol w x).val i i)) := by
            rw [Complex.ofReal_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Complex.star_def, Complex.add_conj]
            push_cast; ring
          have hNne : (N : ℂ) ≠ 0 := by
            have h2 : 2 ≤ N := Fact.out; exact_mod_cast (by omega : N ≠ 0)
          have htr_eq : (Matrix.trace (wordHol w x).val).re = ∑ i : Fin N, ((wordHol w x).val i i).re := by
            simp [Matrix.trace, Complex.re_sum]
          rw [htr_eq, Complex.ofReal_div, Complex.ofReal_natCast, hsum_re]
          field_simp [hNne]
        rw [hre, mul_assoc (1 / (2 * (N : ℂ))), mul_assoc (1 / (2 * (N : ℂ)))]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hrew, integral_const_mul, integral_finset_sum]
      · rw [Finset.sum_eq_zero, mul_zero]
        intro i _
        have hi1 : Integrable (fun x : Cfg N M => (wordHol w x).val i i *
            star (basisProd (N := N) β x) * basisProd (N := N) α x) (cfgHaar N M) :=
          cintM ((((continuous_entry_c i i).comp (continuous_wordHol w)).mul (continuous_basisProd β).star).mul (continuous_basisProd α))
        have hi2 : Integrable (fun x : Cfg N M => star ((wordHol w x).val i i) *
            star (basisProd (N := N) β x) * basisProd (N := N) α x) (cfgHaar N M) :=
          cintM ((((continuous_entry_c i i).comp (continuous_wordHol w)).star.mul (continuous_basisProd β).star).mul (continuous_basisProd α))
        rw [integral_add hi1 hi2, (hall i).1, (hall i).2, add_zero]
      · intro i _
        exact cintM (((((continuous_entry_c i i).comp (continuous_wordHol w)).mul (continuous_basisProd β).star).mul (continuous_basisProd α)).add
          ((((continuous_entry_c i i).comp (continuous_wordHol w)).star.mul (continuous_basisProd β).star).mul (continuous_basisProd α)))
    obtain ⟨i, hi | hi⟩ := hdiag_ne
    · obtain ⟨hin, hout⟩ := wordHol_matrix_band w hw α β i i hi
      rw [← hα_sh, ← hβ_sh]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · by_cases hw_e : e ∈ w.map SignedLink.link
        · exact hin e hw_e
        · unfold multiShellOf; rw [hout e hw_e]; simp
      · have hnot : e ∉ w.map SignedLink.link := fun h => he (hsupp e h)
        unfold multiShellOf; rw [hout e hnot]
    · have hconj_ne : ∫ x : Cfg N M, (wordHol w x).val i i *
          star (basisProd (N := N) α x) * basisProd (N := N) β x ∂cfgHaar N M ≠ 0 := by
        intro hz
        apply hi
        have hconj := Complex.conjCLE.integral_comp_comm (μ := cfgHaar N M)
          (fun x : Cfg N M => (wordHol w x).val i i * star (basisProd (N := N) α x) * basisProd (N := N) β x)
        rw [hz, map_zero] at hconj
        simp only [Complex.conjCLE_apply, ← Complex.star_def] at hconj
        have heq : (fun x : Cfg N M => star ((wordHol w x).val i i * star (basisProd (N := N) α x) * basisProd (N := N) β x)) =
            fun x => star ((wordHol w x).val i i) * star (basisProd (N := N) β x) * basisProd (N := N) α x := by
          funext x; rw [star_mul, star_mul, star_star]; ring
        rw [heq] at hconj; exact hconj
      obtain ⟨hin, hout⟩ := wordHol_matrix_band w hw β α i i hconj_ne
      rw [← hα_sh, ← hβ_sh]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · by_cases hw_e : e ∈ w.map SignedLink.link
        · rw [abs_sub_comm]; exact hin e hw_e
        · unfold multiShellOf; rw [hout e hw_e]; simp
      · have hnot : e ∉ w.map SignedLink.link := fun h => he (hsupp e h)
        unfold multiShellOf; rw [hout e hnot]

def plaquetteSupp {M : ℕ} (p : Plaquette M) : Finset (Fin M) :=
  (Finset.univ : Finset (Fin 4)).image fun j => (p.links j).link

theorem plaquetteSupp_card_le {M : ℕ} (p : Plaquette M) : (plaquetteSupp p).card ≤ 4 :=
  (Finset.card_image_le).trans (by simp)

def plaquetteHamiltonian {M P : ℕ} (L : PlaquetteModel N M P) (B : ℕ) (g : ℝ) :
    MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B :=
  ∑ e : Fin M, multiKinOp (g ^ 2) e +
    (g ^ 2)⁻¹ • ∑ p : Fin P, multiPotOp (L.plaq p).deficit (L.plaq p).continuous_deficit -
    complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ • ContinuousLinearMap.id ℂ _

structure PlaquetteGalerkin {M P B : ℕ} (L : PlaquetteModel N M P) (g : ℝ)
    (sys : ShellSystem (MultiPolySpace N M B) M P) : Prop where
  supports : sys.supp = fun p => plaquetteSupp (L.plaq p)
  shells : sys.shells = Finset.univ.image (multiShellOf (N := N) (M := M) (B := B))
  projections : sys.Q = multiShellProj
  kinetic : sys.T = fun e => multiKinOp (g ^ 2) e
  potentials : sys.V = fun p => multiPotOp (L.plaq p).deficit (L.plaq p).continuous_deficit
  hamiltonian : sys.A = plaquetteHamiltonian L B g

theorem plaquetteModel_shellSystem (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
        (∀ e, L.linkDegree e ≤ k) →
        ∀ (B : ℕ) (g : ℝ), 0 < g → g ≤ 1 →
          ∃ sys : ShellSystem (MultiPolySpace N M B) M P,
            sys.g = g ∧ sys.kMax = k ∧ sys.J = N ∧
            sys.E0 = complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ ∧
            PlaquetteGalerkin L g sys ∧
            sys.C0 = C_f * Real.sqrt (1 + (k : ℝ)) := by
  obtain ⟨C_f, hCf_nn, hfreeze⟩ := weak_coupling_simultaneous_freezing N
  refine ⟨C_f, hCf_nn, ?_⟩
  intro M P k L hdeg B g hg0 hg1
  let shells : Finset (Fin M → ℕ) := Finset.univ.image (multiShellOf (N := N) (M := M) (B := B))
  let Q : (Fin M → ℕ) → MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B := multiShellProj
  let T : Fin M → MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B := fun e => multiKinOp (g ^ 2) e
  let V : Fin P → MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B :=
    fun p => multiPotOp (L.plaq p).deficit (L.plaq p).continuous_deficit
  let E0 : ℝ := complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹
  let A : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B :=
    ∑ e : Fin M, T e + (g ^ 2)⁻¹ • ∑ p : Fin P, V p - E0 • ContinuousLinearMap.id ℂ _
  refine ⟨{
    g := g
    hg0 := hg0
    hg1 := hg1
    kMax := k
    J := N
    supp := fun p => plaquetteSupp (L.plaq p)
    hsupp := fun p => plaquetteSupp_card_le (L.plaq p)
    hdeg := fun e => by
      have hsub : (Finset.univ.filter fun p : Fin P => e ∈ plaquetteSupp (L.plaq p)) ⊆
          (Finset.univ.filter fun p : Fin P => ∃ j : Fin 4, ((L.plaq p).links j).link = e) := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp.2
        exact ⟨j, hj⟩
      exact (Finset.card_le_card hsub).trans (hdeg e)
    shells := shells
    Q := Q
    Q_sa := fun j => by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      rw [PiLp.inner_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro α _
      change (v.ofLp α) * star (if multiShellOf α = j then u.ofLp α else 0) =
        (if multiShellOf α = j then v.ofLp α else 0) * star (u.ofLp α)
      by_cases h : multiShellOf α = j <;> simp [h]
    Q_idem := fun j => by
      ext v α
      change (if multiShellOf α = j then (if multiShellOf α = j then v.ofLp α else 0) else 0) =
        (if multiShellOf α = j then v.ofLp α else 0)
      by_cases h : multiShellOf α = j <;> simp [h]
    Q_orth := fun j j' hne => by
      ext v α
      change (if multiShellOf α = j then (if multiShellOf α = j' then v.ofLp α else 0) else 0) = 0
      by_cases h1 : multiShellOf α = j
      · simp [h1, hne]
      · simp [h1]
    Q_sum := fun v => by
      ext α
      have hsum : (∑ j ∈ shells, Q j v).ofLp α = ∑ j ∈ shells, (Q j v).ofLp α := by
        have hs : ∀ (S : Finset (Fin M → ℕ)) (F : (Fin M → ℕ) → MultiPolySpace N M B),
            (∑ j ∈ S, F j).ofLp α = ∑ j ∈ S, (F j).ofLp α := by
          intro S F; classical
          induction S using Finset.induction_on with
          | empty => rfl
          | insert j S hj ih => simp [Finset.sum_insert hj, ih]
        exact hs shells (fun j => Q j v)
      rw [hsum, Finset.sum_eq_single (multiShellOf α)]
      · change (if multiShellOf α = multiShellOf α then v.ofLp α else 0) = v.ofLp α; simp
      · intro j _ hj; change (if multiShellOf α = j then v.ofLp α else 0) = 0; simp [Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ α)) hnot
    T := T
    T_sa := fun e => by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      rw [PiLp.inner_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro α _
      change v.ofLp α * star (((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * u.ofLp α) =
        (((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * v.ofLp α) * star (u.ofLp α)
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    T_diag := fun e j => by
      ext v α
      change (if multiShellOf α = j then ((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * v.ofLp α else 0) =
        ((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * (if multiShellOf α = j then v.ofLp α else 0)
      by_cases h : multiShellOf α = j <;> simp [h]
    T_lower := fun e j v => by
      rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Complex.re_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro α _
      by_cases h : multiShellOf α = j
      · have hje : (j e : ℝ) ≤ Real.sqrt (polyEigVal N B (α e)) := by
          rw [← h]; exact Nat.floor_le (Real.sqrt_nonneg _)
        have hsq : (j e : ℝ) ^ 2 ≤ polyEigVal N B (α e) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hje 2
          rwa [Real.sq_sqrt (polyEigVal_nonneg B (α e))] at this
        have hL : (⟪(Q j v).ofLp α, (T e (Q j v)).ofLp α⟫_ℂ).re =
            g ^ 2 * polyEigVal N B (α e) * ‖v.ofLp α‖ ^ 2 := by
          change ((((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * (if multiShellOf α = j then v.ofLp α else 0)) *
            star (if multiShellOf α = j then v.ofLp α else 0)).re = _
          simp only [h, ↓reduceIte]
          rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have hR : ‖(Q j v).ofLp α‖ ^ 2 = ‖v.ofLp α‖ ^ 2 := by
          change ‖if multiShellOf α = j then v.ofLp α else 0‖ ^ 2 = _; simp [h]
        rw [hL, hR]
        have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v.ofLp α‖)
        linarith
      · have h0 : (Q j v).ofLp α = 0 := by change (if multiShellOf α = j then v.ofLp α else 0) = 0; simp [h]
        have h1 : (T e (Q j v)).ofLp α = 0 := by
          change ((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * (Q j v).ofLp α = 0; rw [h0, mul_zero]
        rw [h0, h1]; simp
    T_upper := fun e j v => by
      rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Complex.re_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro α _
      by_cases h : multiShellOf α = j
      · have hje : Real.sqrt (polyEigVal N B (α e)) ≤ (j e : ℝ) + 1 := by
          rw [← h]; exact (Nat.lt_floor_add_one _).le
        have hsq : polyEigVal N B (α e) ≤ ((j e : ℝ) + 1) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hje 2
          rwa [Real.sq_sqrt (polyEigVal_nonneg B (α e))] at this
        have hL : (⟪(Q j v).ofLp α, (T e (Q j v)).ofLp α⟫_ℂ).re =
            g ^ 2 * polyEigVal N B (α e) * ‖v.ofLp α‖ ^ 2 := by
          change ((((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * (if multiShellOf α = j then v.ofLp α else 0)) *
            star (if multiShellOf α = j then v.ofLp α else 0)).re = _
          simp only [h, ↓reduceIte]
          rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have hR : ‖(Q j v).ofLp α‖ ^ 2 = ‖v.ofLp α‖ ^ 2 := by
          change ‖if multiShellOf α = j then v.ofLp α else 0‖ ^ 2 = _; simp [h]
        rw [hL, hR]
        have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v.ofLp α‖)
        linarith
      · have h0 : (Q j v).ofLp α = 0 := by change (if multiShellOf α = j then v.ofLp α else 0) = 0; simp [h]
        have h1 : (T e (Q j v)).ofLp α = 0 := by
          change ((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * (Q j v).ofLp α = 0; rw [h0, mul_zero]
        rw [h0, h1]; simp
    V := V
    V_sa := fun p => multiPotOp_sa (L.plaq p).deficit (L.plaq p).continuous_deficit
    V_norm := fun p => multiPotOp_norm_le _ _ (by norm_num) fun x => by
      rw [abs_of_nonneg ((L.plaq p).deficit_nonneg x)]
      have habs := abs_le.mp (normTrace_abs ((L.plaq p).hol x))
      unfold Plaquette.deficit
      linarith
    V_band := fun p j j' v hne => by
      exact wordDeficit_op_band (L.plaq p).word (L.plaq p).word_nodup (plaquetteSupp (L.plaq p))
        (fun e he => by
          simp only [Plaquette.word, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 4))
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Fin 4))
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 4))
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 4)))
        j j' v hne
    E0 := E0
    C0 := C_f * Real.sqrt (1 + (k : ℝ))
    hC0 := mul_nonneg hCf_nn (Real.sqrt_nonneg _)
    A := A
    A_def := fun v => by simp [A]
    freezing := fun S u => by
      have hf := hfreeze L hdeg g hg0 hg1 S (toComplexMultiState u)
      have hT_eq (e : Fin M) : (⟪u, T e u⟫_ℂ).re =
          g ^ 2 * (linkKin e (toComplexMultiState u).re + linkKin e (toComplexMultiState u).im) := by
        rw [toComplexMultiState_linkKin e u, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _
        change ((((g ^ 2 * polyEigVal N B (α e) : ℝ) : ℂ) * u.ofLp α) * star (u.ofLp α)).re = _
        rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      have hV_eq (p : Fin P) : (⟪u, V p u⟫_ℂ).re =
          (∫ x, (L.plaq p).deficit x * (toComplexMultiState u).re.wave x ^ 2 ∂cfgHaar N M) +
          (∫ x, (L.plaq p).deficit x * (toComplexMultiState u).im.wave x ^ 2 ∂cfgHaar N M) := by
        rw [multiPotOp_inner]
        have hc : Integrable (fun x : Cfg N M => ((L.plaq p).deficit x : ℂ) *
            star (evalMultiPoly u x) * evalMultiPoly u x) (cfgHaar N M) :=
          cintM (((Complex.continuous_ofReal.comp (L.plaq p).continuous_deficit).mul
            (continuous_evalMultiPoly u).star).mul (continuous_evalMultiPoly u))
        change Complex.reCLM (∫ x : Cfg N M, ((L.plaq p).deficit x : ℂ) *
          star (evalMultiPoly u x) * evalMultiPoly u x ∂cfgHaar N M) = _
        rw [← Complex.reCLM.integral_comp_comm hc]
        have hi_re : Integrable (fun x : Cfg N M => (L.plaq p).deficit x * (toComplexMultiState u).re.wave x ^ 2) (cfgHaar N M) :=
          cintM ((L.plaq p).continuous_deficit.mul ((toComplexMultiState u).re.cont.pow 2))
        have hi_im : Integrable (fun x : Cfg N M => (L.plaq p).deficit x * (toComplexMultiState u).im.wave x ^ 2) (cfgHaar N M) :=
          cintM ((L.plaq p).continuous_deficit.mul ((toComplexMultiState u).im.cont.pow 2))
        rw [← integral_add hi_re hi_im]
        congr 1; funext x
        simp only [Complex.reCLM_apply, mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_apply, toComplexMultiState]
        ring
      have hA_eq : (⟪u, A u⟫_ℂ).re =
          complexMultiEnergy L (g ^ 2) (g ^ 2)⁻¹ (toComplexMultiState u) - E0 * ‖u‖ ^ 2 := by
        have hAu : A u = (∑ e : Fin M, T e u) + ((g ^ 2)⁻¹ : ℝ) • (∑ p : Fin P, V p u) - E0 • u := by
          change ((∑ e : Fin M, T e) u + ((g ^ 2)⁻¹ : ℝ) • ((∑ p : Fin P, V p) u)) - E0 • u = _
          rw [clm_sum_apply, clm_sum_apply]
        have hAsum : (⟪u, A u⟫_ℂ).re =
            (∑ e : Fin M, (⟪u, T e u⟫_ℂ).re) + (g ^ 2)⁻¹ * (∑ p : Fin P, (⟪u, V p u⟫_ℂ).re) - E0 * ‖u‖ ^ 2 := by
          rw [hAu, inner_sub_right, inner_add_right, inner_sum,
            ← Complex.coe_smul ((g ^ 2)⁻¹) _, ← Complex.coe_smul E0 _,
            inner_smul_right, inner_smul_right, inner_sum,
            Complex.sub_re, Complex.add_re, Complex.re_sum,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.re_sum, inner_self_re_eq_norm_sq]
        rw [hAsum]
        simp_rw [hT_eq, hV_eq]
        unfold complexMultiEnergy multiEnergy totalKin PlaquetteModel.potential
        have hpot_sum : (∫ x, (∑ p : Fin P, (L.plaq p).deficit x) * (toComplexMultiState u).re.wave x ^ 2 ∂cfgHaar N M) +
            (∫ x, (∑ p : Fin P, (L.plaq p).deficit x) * (toComplexMultiState u).im.wave x ^ 2 ∂cfgHaar N M) =
            ∑ p : Fin P, ((∫ x, (L.plaq p).deficit x * (toComplexMultiState u).re.wave x ^ 2 ∂cfgHaar N M) +
              (∫ x, (L.plaq p).deficit x * (toComplexMultiState u).im.wave x ^ 2 ∂cfgHaar N M)) := by
          simp_rw [Finset.sum_mul]
          have hi_re (p : Fin P) : Integrable (fun x : Cfg N M => (L.plaq p).deficit x * (toComplexMultiState u).re.wave x ^ 2) (cfgHaar N M) :=
            cintM ((L.plaq p).continuous_deficit.mul ((toComplexMultiState u).re.cont.pow 2))
          have hi_im (p : Fin P) : Integrable (fun x : Cfg N M => (L.plaq p).deficit x * (toComplexMultiState u).im.wave x ^ 2) (cfgHaar N M) :=
            cintM ((L.plaq p).continuous_deficit.mul ((toComplexMultiState u).im.cont.pow 2))
          rw [integral_finset_sum Finset.univ fun p _ => hi_re p,
              integral_finset_sum Finset.univ fun p _ => hi_im p,
              Finset.sum_add_distrib]
        have hkin_sum : ∑ e : Fin M, g ^ 2 * (linkKin e (toComplexMultiState u).re + linkKin e (toComplexMultiState u).im) =
            g ^ 2 * ∑ e : Fin M, linkKin e (toComplexMultiState u).re +
            g ^ 2 * ∑ e : Fin M, linkKin e (toComplexMultiState u).im := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _; ring
        rw [hkin_sum, ← hpot_sum]; ring
      have hS_eq : ∑ e ∈ S, (⟪u, T e u⟫_ℂ).re = g ^ 2 * complexSubsetKin S (toComplexMultiState u) := by
        simp_rw [hT_eq]
        unfold complexSubsetKin subsetKin
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _; ring
      rw [hS_eq, hA_eq, ← toComplexMultiState_mass u]
      dsimp [E0]
      linarith
  }, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

def higgsSupport {V M P : ℕ} (G : HiggsLattice N V M P) (q : Fin (P + M)) :
    Finset (Fin (V + M)) :=
  if hq : q.val < P then
    (Finset.univ : Finset (Fin 4)).image fun j =>
      linkIdx (V := V) ((G.gauge.model.plaq ⟨q.val, hq⟩).links j).link
  else
    let e : Fin M := ⟨q.val - P, by omega⟩
    {siteIdx (M := M) (G.gauge.src e), linkIdx (V := V) e, siteIdx (M := M) (G.gauge.dst e)}

def higgsInteraction {V M P : ℕ} (G : HiggsLattice N V M P) (q : Fin (P + M)) :
    List (SignedLink (V + M)) :=
  if hq : q.val < P then liftPlaqWord (V := V) (G.gauge.model.plaq ⟨q.val, hq⟩)
  else higgsBondWord G.gauge.src G.gauge.dst ⟨q.val - P, by omega⟩

def higgsPotential {V M P : ℕ} (G : HiggsLattice N V M P) (B : ℕ) (q : Fin (P + M)) :
    MultiPolySpace N (V + M) B →L[ℂ] MultiPolySpace N (V + M) B :=
  multiPotOp (fun x => 1 - normTrace (wordHol (higgsInteraction G q) x))
    (continuous_const.sub (continuous_normTrace.comp (continuous_wordHol _)))

def higgsHamiltonian {V M P : ℕ} (G : HiggsLattice N V M P) (B : ℕ) (g γ J : ℝ) :
    MultiPolySpace N (V + M) B →L[ℂ] MultiPolySpace N (V + M) B :=
  ∑ i : Fin (V + M), multiKinOp (G.energyCoeff g γ J i) i +
    ∑ q : Fin (P + M), ((if q.val < P then g⁻¹ ^ 2 else J : ℝ) : ℂ) • higgsPotential G B q -
    (G.bottom g γ J : ℂ) • ContinuousLinearMap.id ℂ _

structure HiggsGalerkin {V M P B : ℕ} (G : HiggsLattice N V M P) (g γ J C0_J : ℝ)
    (sys : HiggsShellSystem (MultiPolySpace N (V + M) B) (V + M) (P + M)) : Prop where
  degree : sys.kMax = max G.siteDeg (G.plaqDeg + 1)
  upper : sys.kUpper = max γ 1
  coupling : sys.C_coup = max 1 (max γ C0_J)
  coefficients : sys.k = G.energyCoeff g γ J
  strengths : sys.Jp = fun q => if q.val < P then g⁻¹ ^ 2 else J
  supports : sys.supp = higgsSupport G
  shells : sys.shells = Finset.univ.image (multiShellOf (N := N) (M := V + M) (B := B))
  projections : sys.Q = multiShellProj
  kinetic : sys.T = fun i => multiKinOp (G.energyCoeff g γ J i) i
  potentials : sys.V = higgsPotential G B
  hamiltonian : sys.A = higgsHamiltonian G B g γ J

theorem higgsLattice_shellSystem (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_kin : ℝ, 0 ≤ C_kin ∧
      ∀ {V M P : ℕ} (G : HiggsLattice N V M P) (B : ℕ) {g γ J C0_J : ℝ},
        0 < g → g ≤ 1 → 0 < γ → 1 ≤ J → J ≤ C0_J * g⁻¹ ^ 2 → 0 ≤ C0_J →
        ∃ sys : HiggsShellSystem (MultiPolySpace N (V + M) B) (V + M) (P + M),
          sys.Jstep = N ∧ sys.E0 = G.bottom g γ J ∧
          HiggsGalerkin G g γ J C0_J sys ∧
          sys.C0 = 4 * max 1 γ * C_kin +
            ((G.plaqDeg : ℝ) + C0_J + (G.siteDeg : ℝ)) / (8 * (N : ℝ)) := by
  obtain ⟨C_kin, hCkin_nn, hfreeze⟩ := higgs_simultaneous_freezing_large_J N
  refine ⟨C_kin, hCkin_nn, ?_⟩
  intro V M P G B g γ J C0_J hg0 hg1 hγ hJ1 hJ_ub hC0_J
  let K : ℕ := V + M
  let Q_tot : ℕ := P + M
  let k_fn : Fin K → ℝ := G.energyCoeff g γ J
  let Jp_fn : Fin Q_tot → ℝ := fun q => if q.val < P then g⁻¹ ^ 2 else J
  let supp_fn : Fin Q_tot → Finset (Fin K) := higgsSupport G
  let word_fn : Fin Q_tot → List (SignedLink K) := higgsInteraction G
  have hword_nodup (q : Fin Q_tot) : ((word_fn q).map SignedLink.link).Nodup := by
    dsimp [word_fn, higgsInteraction]; split_ifs with hq
    · exact liftPlaqWord_nodup _
    · exact higgsBondWord_nodup _ _ _ (G.noLoop _)
  have hword_supp (q : Fin Q_tot) (i : Fin K) (hi : i ∈ (word_fn q).map SignedLink.link) :
      i ∈ supp_fn q := by
    dsimp [word_fn, higgsInteraction, supp_fn, higgsSupport] at hi ⊢
    split_ifs with hq
    · simp only [hq, ↓reduceDIte] at hi
      simp only [liftPlaqWord, Plaquette.word, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 4))
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Fin 4))
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 4))
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 4))
    · simp only [hq, ↓reduceDIte] at hi
      simp only [higgsBondWord, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      exact hi
  let shells : Finset (Fin K → ℕ) := Finset.univ.image (multiShellOf (N := N) (M := K) (B := B))
  let Q : (Fin K → ℕ) → MultiPolySpace N K B →L[ℂ] MultiPolySpace N K B := multiShellProj
  let T : Fin K → MultiPolySpace N K B →L[ℂ] MultiPolySpace N K B := fun i => multiKinOp (k_fn i) i
  let W_fn : Fin Q_tot → Cfg N K → ℝ := fun q x => 1 - normTrace (wordHol (word_fn q) x)
  have hW_cont (q : Fin Q_tot) : Continuous (W_fn q) :=
    continuous_const.sub (continuous_normTrace.comp (continuous_wordHol (word_fn q)))
  let V_op : Fin Q_tot → MultiPolySpace N K B →L[ℂ] MultiPolySpace N K B :=
    fun q => multiPotOp (W_fn q) (hW_cont q)
  let E0 : ℝ := G.bottom g γ J
  let C0 : ℝ := 4 * max 1 γ * C_kin + ((G.plaqDeg : ℝ) + C0_J + (G.siteDeg : ℝ)) / (8 * (N : ℝ))
  let A : MultiPolySpace N K B →L[ℂ] MultiPolySpace N K B :=
    ∑ i : Fin K, T i + ∑ q : Fin Q_tot, (Jp_fn q : ℂ) • V_op q - (E0 : ℂ) • ContinuousLinearMap.id ℂ _
  refine ⟨{
    k := k_fn
    Jp := Jp_fn
    kMax := max G.siteDeg (G.plaqDeg + 1)
    Jstep := N
    kUpper := max γ 1
    C_coup := max 1 (max γ C0_J)
    C0 := C0
    hk0 := fun i => by dsimp [k_fn, HiggsLattice.energyCoeff]; split_ifs <;> positivity
    hk_ub := fun i => by
      dsimp [k_fn, HiggsLattice.energyCoeff]
      split_ifs
      · have h1 : γ / J ≤ γ := div_le_self hγ.le hJ1
        exact h1.trans (le_max_left _ _)
      · have h1 : g ^ 2 ≤ 1 := by nlinarith
        exact h1.trans (le_max_right _ _)
    hkUpper := by positivity
    hJp0 := fun q => by dsimp [Jp_fn]; split_ifs <;> positivity
    hC_coup := by positivity
    hC0 := by dsimp [C0]; positivity
    supp := supp_fn
    hsupp := fun q => by
      dsimp [supp_fn, higgsSupport]; split_ifs with hq
      · exact Finset.card_image_le.trans (by simp)
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
    hdeg := fun i => by
      by_cases hi : i.val < V
      · let x : Fin V := ⟨i.val, hi⟩
        have hix : i = siteIdx (M := M) x := Fin.ext rfl
        have hsub : (Finset.univ.filter fun q : Fin Q_tot => i ∈ supp_fn q) ⊆
            (Finset.univ.filter fun e : Fin M => G.gauge.src e = x ∨ G.gauge.dst e = x).image
              (fun e : Fin M => (⟨P + e.val, by omega⟩ : Fin Q_tot)) := by
          intro q hq
          rw [Finset.mem_filter] at hq
          have hnotP : ¬ q.val < P := by
            intro hlt
            dsimp [supp_fn, higgsSupport] at hq
            simp only [hlt, ↓reduceDIte] at hq
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq.2
            exact siteIdx_ne_linkIdx x _ (hix.symm.trans hj.symm)
          dsimp [supp_fn, higgsSupport] at hq
          simp only [hnotP, ↓reduceDIte] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          refine Finset.mem_image.mpr ⟨⟨q.val - P, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hq.2 with h1 | h2 | h3
          · left; exact Fin.ext (by have := congrArg Fin.val (hix.symm.trans h1); simpa [siteIdx] using this.symm)
          · exact absurd (hix.symm.trans h2) (siteIdx_ne_linkIdx x _)
          · right; exact Fin.ext (by have := congrArg Fin.val (hix.symm.trans h3); simpa [siteIdx] using this.symm)
        calc
          (Finset.univ.filter fun q : Fin Q_tot => i ∈ supp_fn q).card
              ≤ ((Finset.univ.filter fun e : Fin M => G.gauge.src e = x ∨ G.gauge.dst e = x).image _).card :=
            Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun e : Fin M => G.gauge.src e = x ∨ G.gauge.dst e = x).card :=
            Finset.card_image_le
          _ ≤ G.siteDeg := G.siteDeg_bound x
          _ ≤ max G.siteDeg (G.plaqDeg + 1) := le_max_left _ _
      · let e : Fin M := ⟨i.val - V, by omega⟩
        have hie : i = linkIdx (V := V) e := Fin.ext (by dsimp [linkIdx, e]; omega)
        let sP : Finset (Fin Q_tot) :=
          (Finset.univ.filter fun p : Fin P => ∃ j : Fin 4, ((G.gauge.model.plaq p).links j).link = e).image
            (fun p : Fin P => (⟨p.val, by omega⟩ : Fin Q_tot))
        let qE : Fin Q_tot := ⟨P + e.val, by omega⟩
        have hsub : (Finset.univ.filter fun q : Fin Q_tot => i ∈ supp_fn q) ⊆ insert qE sP := by
          intro q hq
          rw [Finset.mem_filter] at hq
          by_cases hlt : q.val < P
          · apply Finset.mem_insert_of_mem
            dsimp [supp_fn, higgsSupport] at hq
            simp only [hlt, ↓reduceDIte] at hq
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq.2
            have he_eq : ((G.gauge.model.plaq ⟨q.val, hlt⟩).links j).link = e :=
              Fin.ext (by have := congrArg Fin.val (hj.trans hie); dsimp [linkIdx] at this; omega)
            refine Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, ?_, Fin.ext rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, ⟨j, he_eq⟩⟩
          · dsimp [supp_fn, higgsSupport] at hq
            simp only [hlt, ↓reduceDIte] at hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq.2 with h1 | h2 | h3
            · exact absurd (hie.symm.trans h1).symm (siteIdx_ne_linkIdx _ e)
            · have heq : q = qE := Fin.ext (by
                have := congrArg Fin.val (hie.symm.trans h2); dsimp [linkIdx, e, qE] at this ⊢; omega)
              rw [heq]; exact Finset.mem_insert_self _ _
            · exact absurd (hie.symm.trans h3).symm (siteIdx_ne_linkIdx _ e)
        calc
          (Finset.univ.filter fun q : Fin Q_tot => i ∈ supp_fn q).card
              ≤ (insert qE sP).card := Finset.card_le_card hsub
          _ ≤ sP.card + 1 := Finset.card_insert_le _ _
          _ ≤ G.gauge.model.linkDegree e + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ G.plaqDeg + 1 := Nat.add_le_add_right (G.plaqDeg_bound e) 1
          _ ≤ max G.siteDeg (G.plaqDeg + 1) := le_max_right _ _
    hcoup := fun q i hi => by
      dsimp [Jp_fn, supp_fn, higgsSupport] at hi ⊢
      split_ifs with hq
      · simp only [hq, ↓reduceDIte] at hi
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
        have hnot : ¬ i.val < V := by rw [← hj]; dsimp [linkIdx]; omega
        have hk : k_fn i = g ^ 2 := by dsimp [k_fn, HiggsLattice.energyCoeff]; simp [hnot]
        rw [hk, ← mul_pow, inv_mul_cancel₀ hg0.ne', one_pow]
        exact le_max_left _ _
      · simp only [hq, ↓reduceDIte] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        let e : Fin M := ⟨q.val - P, by omega⟩
        rcases hi with rfl | rfl | rfl
        · have hk : k_fn (siteIdx (M := M) (G.gauge.src e)) = γ / J := by
            dsimp [k_fn, HiggsLattice.energyCoeff, siteIdx]; simp
          rw [hk, mul_div_cancel₀ γ (by linarith)]
          exact (le_max_left _ _).trans (le_max_right _ _)
        · have hnot : ¬ (linkIdx (V := V) e).val < V := by dsimp [linkIdx]; omega
          have hk : k_fn (linkIdx (V := V) e) = g ^ 2 := by
            dsimp [k_fn, HiggsLattice.energyCoeff]; simp [hnot]
          rw [hk]
          have hJg2 : J * g ^ 2 ≤ C0_J := by
            have h1 := mul_le_mul_of_nonneg_right hJ_ub (sq_nonneg g)
            have hgg : g⁻¹ ^ 2 * g ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg0.ne', one_pow]
            rw [mul_assoc, hgg, mul_one] at h1; exact h1
          exact hJg2.trans ((le_max_right _ _).trans (le_max_right _ _))
        · have hk : k_fn (siteIdx (M := M) (G.gauge.dst e)) = γ / J := by
            dsimp [k_fn, HiggsLattice.energyCoeff, siteIdx]; simp
          rw [hk, mul_div_cancel₀ γ (by linarith)]
          exact (le_max_left _ _).trans (le_max_right _ _)
    shells := shells
    Q := Q
    Q_sa := fun j => by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v; rw [PiLp.inner_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro α _
      change v.ofLp α * star (if multiShellOf α = j then u.ofLp α else 0) =
        (if multiShellOf α = j then v.ofLp α else 0) * star (u.ofLp α)
      by_cases h : multiShellOf α = j <;> simp [h]
    Q_idem := fun j => by
      ext v α
      change (if multiShellOf α = j then (if multiShellOf α = j then v.ofLp α else 0) else 0) =
        (if multiShellOf α = j then v.ofLp α else 0)
      by_cases h : multiShellOf α = j <;> simp [h]
    Q_orth := fun j j' hne => by
      ext v α
      change (if multiShellOf α = j then (if multiShellOf α = j' then v.ofLp α else 0) else 0) = 0
      by_cases h1 : multiShellOf α = j
      · simp [h1, hne]
      · simp [h1]
    Q_sum := fun v => by
      ext α
      have hs : ∀ (S : Finset (Fin K → ℕ)) (F : (Fin K → ℕ) → MultiPolySpace N K B),
          (∑ j ∈ S, F j).ofLp α = ∑ j ∈ S, (F j).ofLp α := by
        intro S F; classical
        induction S using Finset.induction_on with
        | empty => rfl
        | insert j S hj ih => simp [Finset.sum_insert hj, ih]
      rw [hs, Finset.sum_eq_single (multiShellOf α)]
      · change (if multiShellOf α = multiShellOf α then v.ofLp α else 0) = v.ofLp α; simp
      · intro j _ hj; change (if multiShellOf α = j then v.ofLp α else 0) = 0; simp [Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ α)) hnot
    T := T
    T_sa := fun i => by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v; rw [PiLp.inner_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro α _
      change v.ofLp α * star (((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * u.ofLp α) =
        (((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * v.ofLp α) * star (u.ofLp α)
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    T_diag := fun i j => by
      ext v α
      change (if multiShellOf α = j then ((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * v.ofLp α else 0) =
        ((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * (if multiShellOf α = j then v.ofLp α else 0)
      by_cases h : multiShellOf α = j <;> simp [h]
    T_lower := fun i j v => by
      have hk0 : 0 < k_fn i := by dsimp [k_fn, HiggsLattice.energyCoeff]; split_ifs <;> positivity
      rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Complex.re_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro α _
      by_cases h : multiShellOf α = j
      · have hje : (j i : ℝ) ≤ Real.sqrt (polyEigVal N B (α i)) := by
          rw [← h]; exact Nat.floor_le (Real.sqrt_nonneg _)
        have hsq : (j i : ℝ) ^ 2 ≤ polyEigVal N B (α i) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hje 2
          rwa [Real.sq_sqrt (polyEigVal_nonneg B (α i))] at this
        have hL : (⟪(Q j v).ofLp α, (T i (Q j v)).ofLp α⟫_ℂ).re =
            k_fn i * polyEigVal N B (α i) * ‖v.ofLp α‖ ^ 2 := by
          change ((((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * (if multiShellOf α = j then v.ofLp α else 0)) *
            star (if multiShellOf α = j then v.ofLp α else 0)).re = _
          simp only [h, ↓reduceIte]
          rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have hR : ‖(Q j v).ofLp α‖ ^ 2 = ‖v.ofLp α‖ ^ 2 := by
          change ‖if multiShellOf α = j then v.ofLp α else 0‖ ^ 2 = _; simp [h]
        rw [hL, hR]
        have h1 := mul_le_mul_of_nonneg_left hsq hk0.le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v.ofLp α‖)
        linarith
      · have h0 : (Q j v).ofLp α = 0 := by change (if multiShellOf α = j then v.ofLp α else 0) = 0; simp [h]
        have h1 : (T i (Q j v)).ofLp α = 0 := by
          change ((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * (Q j v).ofLp α = 0; rw [h0, mul_zero]
        rw [h0, h1]; simp
    V := V_op
    V_sa := fun q => multiPotOp_sa (W_fn q) (hW_cont q)
    V_norm := fun q => multiPotOp_norm_le _ _ (by norm_num) fun x => by
      have habs := abs_le.mp (normTrace_abs (wordHol (word_fn q) x))
      dsimp [W_fn]
      rw [abs_of_nonneg (by linarith)]; linarith
    V_band := fun q j j' v hne =>
      wordDeficit_op_band (word_fn q) (hword_nodup q) (supp_fn q) (hword_supp q) j j' v hne
    E0 := E0
    A := A
    A_def := fun v => by simp [A]; rfl
    freezing := fun S u => by
      have hf_re := hfreeze G hg0 hg1 hγ hJ1 hJ_ub hC0_J S (toComplexMultiState u).re
      have hf_im := hfreeze G hg0 hg1 hγ hJ1 hJ_ub hC0_J S (toComplexMultiState u).im
      have hT_eq (i : Fin K) : (⟪u, T i u⟫_ℂ).re =
          k_fn i * (linkKin i (toComplexMultiState u).re + linkKin i (toComplexMultiState u).im) := by
        rw [toComplexMultiState_linkKin i u, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _
        change ((((k_fn i * polyEigVal N B (α i) : ℝ) : ℂ) * u.ofLp α) * star (u.ofLp α)).re = _
        rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      have hV_eq (q : Fin Q_tot) : (⟪u, V_op q u⟫_ℂ).re =
          (∫ z, W_fn q z * (toComplexMultiState u).re.wave z ^ 2 ∂cfgHaar N K) +
          (∫ z, W_fn q z * (toComplexMultiState u).im.wave z ^ 2 ∂cfgHaar N K) := by
        rw [multiPotOp_inner]
        have hc : Integrable (fun z : Cfg N K => (W_fn q z : ℂ) *
            star (evalMultiPoly u z) * evalMultiPoly u z) (cfgHaar N K) :=
          cintM (((Complex.continuous_ofReal.comp (hW_cont q)).mul
            (continuous_evalMultiPoly u).star).mul (continuous_evalMultiPoly u))
        change Complex.reCLM (∫ z : Cfg N K, (W_fn q z : ℂ) *
          star (evalMultiPoly u z) * evalMultiPoly u z ∂cfgHaar N K) = _
        rw [← Complex.reCLM.integral_comp_comm hc]
        have hi_re : Integrable (fun z : Cfg N K => W_fn q z * (toComplexMultiState u).re.wave z ^ 2) (cfgHaar N K) :=
          cintM ((hW_cont q).mul ((toComplexMultiState u).re.cont.pow 2))
        have hi_im : Integrable (fun z : Cfg N K => W_fn q z * (toComplexMultiState u).im.wave z ^ 2) (cfgHaar N K) :=
          cintM ((hW_cont q).mul ((toComplexMultiState u).im.cont.pow 2))
        rw [← integral_add hi_re hi_im]
        congr 1; funext z
        simp only [Complex.reCLM_apply, mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_apply, toComplexMultiState]
        ring
      have hpot_split : ∑ q : Fin Q_tot, Jp_fn q * (⟪u, V_op q u⟫_ℂ).re =
          g⁻¹ ^ 2 * ((∫ z, G.magPot z * (toComplexMultiState u).re.wave z ^ 2 ∂cfgHaar N K) +
            (∫ z, G.magPot z * (toComplexMultiState u).im.wave z ^ 2 ∂cfgHaar N K)) +
          J * ((∫ z, G.higgsPot z * (toComplexMultiState u).re.wave z ^ 2 ∂cfgHaar N K) +
            (∫ z, G.higgsPot z * (toComplexMultiState u).im.wave z ^ 2 ∂cfgHaar N K)) := by
        rw [Fin.sum_univ_add]
        congr 1
        · have h1 (p : Fin P) : Jp_fn (Fin.castAdd M p) * (⟪u, V_op (Fin.castAdd M p) u⟫_ℂ).re =
              g⁻¹ ^ 2 * ((∫ z, (G.gauge.model.plaq p).deficit (fun e => z (linkIdx e)) *
                (toComplexMultiState u).re.wave z ^ 2 ∂cfgHaar N K) +
                (∫ z, (G.gauge.model.plaq p).deficit (fun e => z (linkIdx e)) *
                (toComplexMultiState u).im.wave z ^ 2 ∂cfgHaar N K)) := by
            rw [hV_eq]
            have hlt : (Fin.castAdd M p).val < P := p.isLt
            have hJ' : Jp_fn (Fin.castAdd M p) = g⁻¹ ^ 2 := by dsimp [Jp_fn]; simp
            have hW' : W_fn (Fin.castAdd M p) = fun z => (G.gauge.model.plaq p).deficit (fun e => z (linkIdx e)) := by
              funext z; dsimp [W_fn, word_fn, higgsInteraction]
              split_ifs with h
              · rw [wordHol_liftPlaqWord]; rfl
              · exact absurd hlt h
            rw [hJ', hW']
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_add_distrib]
          congr 1
          · have hpi (p : Fin P) : Integrable (fun z : Cfg N K =>
                (G.gauge.model.plaq p).deficit (fun e => z (linkIdx e)) * (toComplexMultiState u).re.wave z ^ 2) (cfgHaar N K) :=
              cintM (((G.gauge.model.plaq p).continuous_deficit.comp
                (continuous_pi fun e => continuous_apply (linkIdx e))).mul ((toComplexMultiState u).re.cont.pow 2))
            rw [← integral_finset_sum Finset.univ fun p _ => hpi p]
            congr 1; funext z; unfold HiggsLattice.magPot PlaquetteModel.potential; rw [Finset.sum_mul]
          · have hpi (p : Fin P) : Integrable (fun z : Cfg N K =>
                (G.gauge.model.plaq p).deficit (fun e => z (linkIdx e)) * (toComplexMultiState u).im.wave z ^ 2) (cfgHaar N K) :=
              cintM (((G.gauge.model.plaq p).continuous_deficit.comp
                (continuous_pi fun e => continuous_apply (linkIdx e))).mul ((toComplexMultiState u).im.cont.pow 2))
            rw [← integral_finset_sum Finset.univ fun p _ => hpi p]
            congr 1; funext z; unfold HiggsLattice.magPot PlaquetteModel.potential; rw [Finset.sum_mul]
        · have h2 (e : Fin M) : Jp_fn (Fin.natAdd P e) * (⟪u, V_op (Fin.natAdd P e) u⟫_ℂ).re =
              J * ((∫ z, higgsBondDeficit G.gauge.src G.gauge.dst e z *
                (toComplexMultiState u).re.wave z ^ 2 ∂cfgHaar N K) +
                (∫ z, higgsBondDeficit G.gauge.src G.gauge.dst e z *
                (toComplexMultiState u).im.wave z ^ 2 ∂cfgHaar N K)) := by
            rw [hV_eq]
            have hnot : ¬ (Fin.natAdd P e).val < P := by dsimp; omega
            have hJ' : Jp_fn (Fin.natAdd P e) = J := by dsimp [Jp_fn]; simp
            have hW' : W_fn (Fin.natAdd P e) = higgsBondDeficit G.gauge.src G.gauge.dst e := by
              funext z; dsimp [W_fn, word_fn, higgsInteraction]
              split_ifs with h
              · exact absurd h hnot
              · simp only [Nat.add_sub_cancel_left]; rfl
            rw [hJ', hW']
          simp_rw [h2, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_add_distrib]
          congr 1
          · have hei (e : Fin M) : Integrable (fun z : Cfg N K =>
                higgsBondDeficit G.gauge.src G.gauge.dst e z * (toComplexMultiState u).re.wave z ^ 2) (cfgHaar N K) :=
              cintM ((continuous_higgsBondDeficit _ _ e).mul ((toComplexMultiState u).re.cont.pow 2))
            rw [← integral_finset_sum Finset.univ fun e _ => hei e]
            congr 1; funext z; unfold HiggsLattice.higgsPot; rw [Finset.sum_mul]
          · have hei (e : Fin M) : Integrable (fun z : Cfg N K =>
                higgsBondDeficit G.gauge.src G.gauge.dst e z * (toComplexMultiState u).im.wave z ^ 2) (cfgHaar N K) :=
              cintM ((continuous_higgsBondDeficit _ _ e).mul ((toComplexMultiState u).im.cont.pow 2))
            rw [← integral_finset_sum Finset.univ fun e _ => hei e]
            congr 1; funext z; unfold HiggsLattice.higgsPot; rw [Finset.sum_mul]
      have hA_eq : (⟪u, A u⟫_ℂ).re =
          G.energy g γ J (toComplexMultiState u).re + G.energy g γ J (toComplexMultiState u).im - E0 * ‖u‖ ^ 2 := by
        have hAu : A u = (∑ i : Fin K, T i u) + (∑ q : Fin Q_tot, (Jp_fn q : ℂ) • V_op q u) - (E0 : ℂ) • u := by
          change ((∑ i : Fin K, T i) u + (∑ q : Fin Q_tot, (Jp_fn q : ℂ) • V_op q) u) - (E0 : ℂ) • u = _
          rw [clm_sum_apply, clm_sum_apply]
          rfl
        have hAsum : (⟪u, A u⟫_ℂ).re =
            (∑ i : Fin K, (⟪u, T i u⟫_ℂ).re) + (∑ q : Fin Q_tot, Jp_fn q * (⟪u, V_op q u⟫_ℂ).re) - E0 * ‖u‖ ^ 2 := by
          rw [hAu, inner_sub_right, inner_add_right, inner_sum, inner_sum, inner_smul_right,
            Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.re_sum,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            inner_self_re_eq_norm_sq]
          congr 2; congr 1; funext q
          rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hAsum, hpot_split]
        simp_rw [hT_eq]
        unfold HiggsLattice.energy
        have hk_sum : ∑ i : Fin K, k_fn i * (linkKin i (toComplexMultiState u).re + linkKin i (toComplexMultiState u).im) =
            (∑ i : Fin K, k_fn i * linkKin i (toComplexMultiState u).re) +
            (∑ i : Fin K, k_fn i * linkKin i (toComplexMultiState u).im) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hk_sum]; ring
      have hS_eq : ∑ i ∈ S, (⟪u, T i u⟫_ℂ).re =
          (∑ i ∈ S, G.energyCoeff g γ J i * linkKin i (toComplexMultiState u).re) +
          (∑ i ∈ S, G.energyCoeff g γ J i * linkKin i (toComplexMultiState u).im) := by
        simp_rw [hT_eq]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; dsimp [k_fn]; ring
      have hmass : multiMass (toComplexMultiState u).re + multiMass (toComplexMultiState u).im = ‖u‖ ^ 2 :=
        toComplexMultiState_mass u
      rw [hS_eq, hA_eq, ← hmass]
      dsimp [E0, C0]
      linarith
  }, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem plaquetteModel_concrete_agmon_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
        (∀ e, L.linkDegree e ≤ k) →
        ∀ (B : ℕ) (g : ℝ), 0 < g → g ≤ 1 →
          ∃ sys : ShellSystem (MultiPolySpace N M B) M P,
            sys.g = g ∧ sys.kMax = k ∧ sys.J = N ∧
            sys.E0 = complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ ∧
            PlaquetteGalerkin L g sys ∧
            sys.C0 = C_f * Real.sqrt (1 + (k : ℝ)) ∧
            (∀ (Win : Submodule ℂ (MultiPolySpace N M B)) (E : ℝ), 0 ≤ E →
              (∀ ψ ∈ Win, plaquetteHamiltonian L B g ψ ∈ Win) →
              (∀ ψ ∈ Win, ‖plaquetteHamiltonian L B g ψ‖ ≤ E * ‖ψ‖) →
              (∀ (S : Finset (Fin M)) (b : ℝ) (φ : MultiPolySpace N M B), φ ∈ Win →
                ‖sys.diagWeight (sys.agmonWeight S sys.agmonAlpha b) φ‖ ≤
                  Real.sqrt 2 * Real.exp (2 * sys.agmonAlpha * (E + (sys.C0 + 1) * (S.card : ℝ))) * ‖φ‖) ∧
              (∀ (e : Fin M) (R : ℝ), 0 ≤ R → ∀ φ ∈ Win,
                let α := sys.agmonAlpha
                let C1 := sys.C0 + 1
                let K_α := 2 + 12 / α + 576 / α ^ 2
                let Excess := sys.shells.filter fun j => R < sys.g * ((j e : ℝ) + 1)
                let P_exc : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B := ∑ j ∈ Excess, sys.Q j
                ‖sys.T e φ‖ ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖ ∧
                ‖(sys.T e - (R ^ 2 : ℂ) • (1 : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B)) (P_exc φ)‖ ≤
                  Real.sqrt 2 * K_α *
                    Real.exp (2 * α * (E + C1) -
                      (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)) * ‖φ‖)) := by
  obtain ⟨C_f, hCf, hsys⟩ := plaquetteModel_shellSystem N
  refine ⟨C_f, hCf, fun L hdeg B g hg0 hg1 => ?_⟩
  obtain ⟨sys, hg, hk, hJ, hE0, hgal, hC0⟩ := hsys L hdeg B g hg0 hg1
  refine ⟨sys, hg, hk, hJ, hE0, hgal, hC0, fun Win E hE hinv hnorm => ?_⟩
  rw [← hgal.hamiltonian] at hinv hnorm
  have : FiniteDimensional ℂ Win := Submodule.finiteDimensional_of_le (le_top : Win ≤ ⊤)
  refine ⟨fun S b φ hφ => sys.agmon_uniform_bound Win E hE hinv hnorm S b φ hφ,
    fun e R hR φ hφ => ?_⟩
  have hm := sys.single_link_moment_and_excess_tail Win E hE hinv hnorm e R hR φ hφ
  exact ⟨hm.1, hm.2.1⟩

theorem higgsLattice_concrete_agmon_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_kin : ℝ, 0 ≤ C_kin ∧
      ∀ {V M P : ℕ} (G : HiggsLattice N V M P) (B : ℕ) {g γ J C0_J : ℝ},
        0 < g → g ≤ 1 → 0 < γ → 1 ≤ J → J ≤ C0_J * g⁻¹ ^ 2 → 0 ≤ C0_J →
        ∃ sys : HiggsShellSystem (MultiPolySpace N (V + M) B) (V + M) (P + M),
          sys.Jstep = N ∧ sys.E0 = G.bottom g γ J ∧
          HiggsGalerkin G g γ J C0_J sys ∧
          sys.C0 = 4 * max 1 γ * C_kin +
            ((G.plaqDeg : ℝ) + C0_J + (G.siteDeg : ℝ)) / (8 * (N : ℝ)) ∧
          (∀ (Win : Submodule ℂ (MultiPolySpace N (V + M) B)) (E : ℝ), 0 ≤ E →
            (∀ ψ ∈ Win, higgsHamiltonian G B g γ J ψ ∈ Win) →
            (∀ ψ ∈ Win, ‖higgsHamiltonian G B g γ J ψ‖ ≤ E * ‖ψ‖) →
            ∀ (S : Finset (Fin (V + M))) (b : ℝ) (φ : MultiPolySpace N (V + M) B), φ ∈ Win →
              let α : ℝ := min (1 / (2 * ((sys.Jstep : ℝ) + 1)))
                (1 / (8 * ((sys.Jstep : ℝ) + 1) *
                  Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
                    (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)))
              ‖sys.diagWeight (sys.agmonWeight S α b) φ‖ ≤
                Real.sqrt 2 * Real.exp (2 * α * (E + (sys.C0 + 1) * (S.card : ℝ))) * ‖φ‖) := by
  obtain ⟨C_kin, hCkin, hsys⟩ := higgsLattice_shellSystem N
  refine ⟨C_kin, hCkin, fun G B g γ J C0_J hg0 hg1 hγ hJ1 hJ_ub hC0_J => ?_⟩
  obtain ⟨sys, hJ, hE0, hgal, hC0⟩ := hsys G B hg0 hg1 hγ hJ1 hJ_ub hC0_J
  refine ⟨sys, hJ, hE0, hgal, hC0, fun Win E hE hinv hnorm S b φ hφ => ?_⟩
  rw [← hgal.hamiltonian] at hinv hnorm
  have : FiniteDimensional ℂ Win := Submodule.finiteDimensional_of_le (le_top : Win ≤ ⊤)
  exact sys.agmon_uniform_bound Win E hE hinv hnorm S b φ hφ

end MultiLinkGalerkinShellSystem

section WeylCasimirNormalization

theorem weylCasimir_fundamental {N : ℕ} [Fact (2 ≤ N)] :
    Digitization.HardWall.weylCasimir (fun i : Fin N => if i.val = 0 then 1 else 0) =
      fundamentalCasimir N := by
  have hN2 : 2 ≤ N := Fact.out
  have hNpos : 0 < N := by omega
  have h0 : (⟨0, hNpos⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  unfold Digitization.HardWall.weylCasimir fundamentalCasimir
  have hs1 : ∑ i : Fin N, ((if i.val = 0 then (1 : ℕ) else 0 : ℕ) : ℝ) *
      (((if i.val = 0 then (1 : ℕ) else 0 : ℕ) : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) = (N : ℝ) := by
    rw [Finset.sum_eq_single ⟨0, hNpos⟩]
    · simp; ring
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd h0 h
  have hs2 : ∑ i : Fin N, ((if i.val = 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hNpos⟩]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd h0 h
  rw [hs1, hs2]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hcast : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hcast]
  field_simp [hNne]

end WeylCasimirNormalization

end Digitization.ConcreteShellSystem
