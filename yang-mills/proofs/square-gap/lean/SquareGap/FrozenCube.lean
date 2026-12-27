module

public import SquareGap.FrozenTime

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

section Averages

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

lemma expect_le_of_fibres (S F : Fun E) (ι : I ↪ E) {c : ℝ}
    (h : ∀ V : E → SU2, gibbsExpect (fibre S ι V) (fibre F ι V) ≤ c) : gibbsExpect S F ≤ c := by
  have key : 0 ≤ gibbsExpect S (ContinuousMap.const _ c - F : Fun E) := by
    refine expect_nonneg_of_block S _ (univ.map ι) fun U => ?_
    rw [block_integral ι U fun W => (ContinuousMap.const _ c - F : Fun E) W * Real.exp (S W)]
    set T := fibre S ι U
    set G := fibre F ι U
    have z := gibbsPartition_pos (measurable T) (bounded T)
    have e : ∫ u, (ContinuousMap.const _ c - F : Fun E) (Function.extend ι u U) *
        Real.exp (S (Function.extend ι u U)) ∂piHaar I =
          gibbsPartition T * gibbsExpect T (ContinuousMap.const _ c - G : Fun I) := by
      unfold gibbsExpect
      rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]; rfl
    have d : gibbsExpect T (ContinuousMap.const _ c - G : Fun I) = c - gibbsExpect T G := by
      have := gibbsExpect_sub (measurable T) (bounded T) (measurable (ContinuousMap.const _ c : Fun I))
        (bounded (ContinuousMap.const _ c : Fun I)) (measurable G) (bounded G)
      refine this.trans ?_
      congr 1
      exact gibbsExpect_const (measurable T) (bounded T) c
    rw [e, d]
    exact mul_nonneg z.le (sub_nonneg.mpr (h U))
  have d : gibbsExpect S (ContinuousMap.const _ c - F : Fun E) = c - gibbsExpect S F := by
    have := gibbsExpect_sub (measurable S) (bounded S) (measurable (ContinuousMap.const _ c : Fun E))
      (bounded (ContinuousMap.const _ c : Fun E)) (measurable F) (bounded F)
    refine this.trans ?_
    congr 1
    exact gibbsExpect_const (measurable S) (bounded S) c
  rw [d] at key
  linarith

lemma expect_near_of_fibres (S F : Fun E) (ι : I ↪ E) {c e : ℝ}
    (h : ∀ V : E → SU2, |gibbsExpect (fibre S ι V) (fibre F ι V) - c| ≤ e) : |gibbsExpect S F - c| ≤ e := by
  have up := expect_le_of_fibres S F ι (c := c + e) fun V => by linarith [(abs_le.mp (h V)).2]
  have low := expect_le_of_fibres S (-F) ι (c := e - c) fun V => by
    have e1 : gibbsExpect (fibre S ι V) (fibre (-F) ι V) = -gibbsExpect (fibre S ι V) (fibre F ι V) := by
      have := gibbsExpect_const_mul (S := fibre S ι V) (c := -1) (F := fibre F ι V)
      rw [neg_one_mul] at this
      rw [← this]
      exact congrArg _ (funext fun u => (neg_one_mul _).symm)
    rw [e1]; linarith [(abs_le.mp (h V)).1]
  have e2 : gibbsExpect S (-F : Fun E) = -gibbsExpect S F := by
    have := gibbsExpect_const_mul (S := S) (c := -1) (F := F)
    rw [neg_one_mul] at this
    rw [← this]
    exact congrArg _ (funext fun u => (neg_one_mul _).symm)
  rw [e2] at low
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Averages

section Switch

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma frozen_indep {F : Fun (Link4 L T)} {X : Finset (Link4 L T)}
    (hX : ∀ e ∉ X, ∀ U u, F (Function.update U e u) = F U) (V : Config4 L T) {e : Moving L T} (he : e.1 ∉ X)
    (U : Moving L T → SU2) (u : SU2) :
    fibre F (into L T) V (Function.update U e u) = fibre F (into L T) V U := by
  change F _ = F _
  rw [← extend_update]
  exact hX _ he _ _

theorem frozen_switch {β l₀ l₁ t₀ t₁ : ℝ} (P : Prices β l₀ l₁ t₀ t₁) :
    ∃ a C : ℝ, 1 < a ∧ 0 ≤ C ∧ ∀ (L T : ℕ) [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T →
      ∀ (V : Config4 L T) (o : Site4 L T) (F : Fun (Link4 L T)) (X : Finset (Link4 L T)) (K : ℕ), (∀ U, |F U| ≤ 1) →
        (∀ e ∉ X, ∀ U u, F (Function.update U e u) = F U) → (∀ e ∈ X, siteDist4 o e.1 ≤ 1) →
        ∀ (D : Finset (Plaq L T)), D ⊆ plaqs L T → (∀ q ∈ D, ∀ e ∈ edges q, K ≤ siteDist4 o e.1) →
        ∀ w w' : Plaq L T → ℝ, (∀ q, 0 ≤ w q) → (∀ q, w q ≤ β) → (∀ q, 0 ≤ w' q) → (∀ q, w' q ≤ β) →
          (∀ q ∉ D, w q = w' q) →
          |gibbsExpect (frozen w V) (fibre F (into L T) V) - gibbsExpect (frozen w' V) (fibre F (into L T) V)| ≤
            D.card * (C * √X.card * a⁻¹ ^ K) := by
  classical
  have hβ0 := P.β0
  set κ := spend l₀ l₁ t₀ t₁ β
  have hκ : κ < 1 := P.total
  have hκ0 : 0 ≤ κ := by
    have h1 := P.time 0 (5 * β) le_rfl hβ0 (by linarith) le_rfl
    rw [zero_mul] at h1
    have h2 := P.l₀0
    have h3 := mul_nonneg P.l₁0 (sq_nonneg β)
    change 0 ≤ 4 * (l₀ + 25 * l₁ * β ^ 2) + 2 * (t₀ - 25 * t₁ * β ^ 2)
    nlinarith
  have k0 : 0 < 1 - κ := by linarith
  have ha : 1 < rate κ := by unfold rate; linarith
  have r0 : 0 < rate κ := by linarith
  set C := 4 / (1 - κ) * rate κ
  have hC : 0 ≤ C := by positivity
  refine ⟨rate κ, C * 2 * Real.exp β * Real.exp β, ha, by positivity, ?_⟩
  set a := rate κ
  intro L T _ _ hL hT V o F X K hF hX dX D
  set F' := fibre F (into L T) V
  set X' : Finset (Moving L T) := univ.filter fun e => e.1 ∈ X
  have cX : √(X'.card : ℝ) ≤ √(X.card : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast card_le_card_of_injOn (fun e : Moving L T => e.1) (fun e he => by simpa [X'] using he)
      fun _ _ _ _ h => Subtype.ext h
  induction D using Finset.induction_on with
  | empty =>
    intro _ _ w w' _ _ _ _ same
    have : w = w' := funext fun q => same q (notMem_empty q)
    simp [this]
  | insert p D hp ih =>
    intro sub far w w' hw0 hw1 hw0' hw1' same
    have hpm : p ∈ plaqs L T := sub (mem_insert_self p D)
    set w₁ := Function.update w p (w' p)
    have b0 : ∀ q, 0 ≤ w₁ q := fun q => by
      by_cases h : q = p
      · subst h; simp [w₁, hw0']
      · simp [w₁, h, hw0]
    have b1 : ∀ q, w₁ q ≤ β := fun q => by
      by_cases h : q = p
      · subst h; simp [w₁, hw1']
      · simp [w₁, h, hw1]
    have rest := ih (fun q hq => sub (mem_insert_of_mem hq)) (fun q hq => far q (mem_insert_of_mem hq))
      w₁ w' b0 b1 hw0' hw1' (fun q hq => by
        by_cases h : q = p
        · subst h; simp [w₁]
        · simp only [w₁, Function.update_of_ne h]
          exact same q fun hh => (mem_insert.mp hh).elim h hq)
    set c := w' p - w p
    have hc : |c| ≤ β := abs_le.mpr ⟨by linarith [hw0' p, hw1 p], by linarith [hw1' p, hw0 p]⟩
    set H₀ : Fun (Link4 L T) := ⟨fun U => c * trace p U, continuous_const.mul (continuous_trace p)⟩
    set H := fibre H₀ (into L T) V
    have hH : ∀ U, |H U| ≤ β := fun U => by
      change |c * trace p _| ≤ β
      rw [abs_mul]
      calc |c| * |trace p _| ≤ β * 1 := mul_le_mul hc (abs_trace_le p _) (abs_nonneg _) hβ0
        _ = β := mul_one β
    set G : Fun (Moving L T) := ⟨fun U => Real.exp (H U), H.continuous.rexp⟩
    set S := frozen w V
    have sum : frozen w₁ V = S + H := by
      ext U
      change ∑ q ∈ plaqs L T, w₁ q * trace q _ = ∑ q ∈ plaqs L T, w q * trace q _ + c * trace p _
      set Z := Function.extend (into L T) U V
      rw [← add_sum_erase _ _ hpm, ← add_sum_erase (plaqs L T) (fun q => w q * trace q Z) hpm]
      have : ∑ q ∈ (plaqs L T).erase p, w₁ q * trace q Z = ∑ q ∈ (plaqs L T).erase p, w q * trace q Z :=
        sum_congr rfl fun q hq => by simp only [w₁, Function.update_of_ne (ne_of_mem_erase hq)]
      rw [this]
      simp only [w₁, Function.update_self, c]
      ring
    have hG : ∀ U, |G U| ≤ Real.exp β := fun U => by
      change |Real.exp (H U)| ≤ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hH U))
    have low : Real.exp (-β) ≤ gibbsExpect S G := by
      have h1 : gibbsExpect S (fun _ => Real.exp (-β)) = Real.exp (-β) :=
        gibbsExpect_const (measurable S) (bounded S) _
      rw [← h1, ← sub_nonneg]
      rw [← gibbsExpect_sub (measurable S) (bounded S) (measurable G) (bounded G)
        measurable_const ⟨|Real.exp (-β)|, fun _ => le_rfl⟩]
      refine expect_nonneg S fun U => sub_nonneg.mpr ?_
      exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (H U), hH U])
    have near : ∀ q : ↥(plaqs L T), ∀ e ∈ part q.1, siteDist4 q.1.1 e.1.1 ≤ 1 := fun q e he => by
      have ne : q.1.2.1 ≠ q.1.2.2 := ne_of_lt (lt_of_mem q.2)
      exact siteDist4_le_one_of_mem_plaqLinks4 (e₁ := (q.1.1, q.1.2.1)) ne (by simp [plaqLinks4]) (mem_part.mp he)
    have cov := decay_of_costs S (fun e => e.1.1) (fun q : ↥(plaqs L T) => q.1.1)
      (frozen_costs P hw0 hw1 hL hT V) near hκ0 hκ o F' G X' (part p) K 1 (Real.exp β)
      (fun U => hF _) hG (fun e he U u => frozen_indep hX V (by simpa [X'] using he) U u)
      (fun e he U u => congrArg Real.exp (frozen_indep (F := H₀) (X := edges p) (fun d hd W z =>
        congrArg (c * ·) (trace_congr fun l hl => Function.update_of_ne (fun h => hd (by rw [← h]; exact hl)) _ _))
          V (fun h => he (mem_part.mpr h)) U u))
      (fun e he => dX e.1 (by simpa [X'] using he))
      (fun e he => far p (mem_insert_self p D) e.1 (mem_part.mp he))
    have two : √((part p).card : ℝ) ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast card_part_le p)
    have ai : 0 ≤ a⁻¹ ^ K := pow_nonneg (inv_nonneg.mpr r0.le) K
    have once : |gibbsExpect S F' - gibbsExpect (frozen w₁ V) F'| ≤
        C * 2 * Real.exp β * Real.exp β * √X.card * a⁻¹ ^ K := by
      have pos : 0 < gibbsExpect S G := (Real.exp_pos _).trans_le low
      have e1 : gibbsExpect S F' - gibbsExpect (frozen w₁ V) F' =
          -((heatBath S).form F' G - (heatBath S).form F' (heatBath S).one *
            (heatBath S).form (heatBath S).one G) / gibbsExpect S G := by
        have t1 : (heatBath S).form F' (heatBath S).one = gibbsExpect S F' :=
          congrArg (gibbsExpect _) (funext fun U => mul_one _)
        have t2 : (heatBath S).form (heatBath S).one G = gibbsExpect S G :=
          congrArg (gibbsExpect _) (funext fun U => one_mul _)
        have t3 : gibbsExpect (frozen w₁ V) F' = (heatBath S).form F' G / gibbsExpect S G := by
          rw [sum]; exact expect_tilt S H F'
        rw [t1, t2, t3]
        field_simp
        ring
      rw [e1, abs_div, abs_neg, abs_of_pos pos, div_le_iff₀ pos]
      refine cov.trans ?_
      have h1 : C * √X'.card * √((part p).card : ℝ) * 1 * Real.exp β * a⁻¹ ^ K ≤
          C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K := by gcongr
      refine h1.trans ?_
      have h2 : 1 ≤ Real.exp β * gibbsExpect S G := by
        calc (1 : ℝ) = Real.exp β * Real.exp (-β) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left low (Real.exp_pos _).le
      have h3 : 0 ≤ C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K := by positivity
      calc C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K
          ≤ C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K * (Real.exp β * gibbsExpect S G) :=
            le_mul_of_one_le_right h3 h2
        _ = _ := by ring
    calc |gibbsExpect S F' - gibbsExpect (frozen w' V) F'|
        ≤ |gibbsExpect S F' - gibbsExpect (frozen w₁ V) F'| +
            |gibbsExpect (frozen w₁ V) F' - gibbsExpect (frozen w' V) F'| := abs_sub_le _ _ _
      _ ≤ C * 2 * Real.exp β * Real.exp β * √X.card * a⁻¹ ^ K +
            D.card * (C * 2 * Real.exp β * Real.exp β * √X.card * a⁻¹ ^ K) := add_le_add once rest
      _ = _ := by rw [card_insert_of_notMem hp]; push_cast; ring

end Switch

section Gauge

variable {L T : ℕ} [NeZero L] [NeZero T]

def clock (s t : Fin T) : ℕ := (t.val + (T - s.val)) % T

def shift (s : Fin T) (n : ℕ) : Fin T := ⟨(s.val + n) % T, Nat.mod_lt _ (NeZero.pos T)⟩

lemma clock_cases (s t : Fin T) : s.val ≤ t.val ∧ clock s t = t.val - s.val ∨
    t.val < s.val ∧ clock s t = t.val + (T - s.val) := by
  have hs := s.isLt
  have ht := t.isLt
  unfold clock
  rcases le_or_gt s.val t.val with h | h
  · left
    refine ⟨h, ?_⟩
    rw [show t.val + (T - s.val) = (t.val - s.val) + T by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨h, Nat.mod_eq_of_lt (by omega)⟩

lemma shift_clock (s t : Fin T) : shift s (clock s t) = t := by
  have hs := s.isLt
  have ht := t.isLt
  apply Fin.ext
  change (s.val + clock s t) % T = t.val
  rcases clock_cases s t with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · rw [show s.val + (t.val - s.val) = t.val by omega, Nat.mod_eq_of_lt ht]
  · rw [show s.val + (t.val + (T - s.val)) = t.val + T by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

lemma clock_next {s t : Fin T} (h : finSuccMod t ≠ s) : clock s (finSuccMod t) = clock s t + 1 := by
  have hs := s.isLt
  have ht := t.isLt
  have ne : (finSuccMod t).val ≠ s.val := fun hh => h (Fin.ext hh)
  have next : (finSuccMod t).val = if t.val + 1 = T then 0 else t.val + 1 := by
    change (t.val + 1) % T = _
    split_ifs with hc
    · rw [hc, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rcases clock_cases s t with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases clock_cases s (finSuccMod t) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] <;>
      split_ifs at next with hc <;> omega

def climb (V : Config4 L T) (s : Fin T) (y : Fin L × Fin L × Fin L) : ℕ → SU2
  | 0 => 1
  | n + 1 => climb V s y n * V ((y.1, y.2.1, y.2.2, shift s n), 3)

def straight (V : Config4 L T) (s : Fin T) (x : Site4 L T) : SU2 :=
  climb V s (x.1, x.2.1, x.2.2.1) (clock s x.2.2.2)

lemma straight_time (V : Config4 L T) (s : Fin T) (x : Site4 L T) (h : finSuccMod x.2.2.2 ≠ s) :
    gaugeTransform4 (straight V s) V (x, 3) = 1 := by
  have e : straight V s (stepSite4 x 3) = straight V s x * V (x, 3) := by
    change climb V s (x.1, x.2.1, x.2.2.1) (clock s (finSuccMod x.2.2.2)) = _
    rw [clock_next h]
    change climb V s _ _ * V ((x.1, x.2.1, x.2.2.1, shift s (clock s x.2.2.2)), 3) = _
    rw [shift_clock]
    rfl
  change straight V s x * V (x, 3) * (straight V s (stepSite4 x 3))⁻¹ = 1
  rw [e, mul_inv_cancel]

lemma trace_gauge (g : Site4 L T → SU2) (q : Plaq L T) (U : Config4 L T) :
    trace q (gaugeTransform4 g U) = trace q U := by
  unfold trace
  rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]

lemma origin_gauge (g : Site4 L T → SU2) (U : Config4 L T) : origin L T (gaugeTransform4 g U) = origin L T U := by
  change (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, trace (base L T, p) _ = (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, _
  simp only [trace_gauge]

theorem frozen_gauge (w : Plaq L T → ℝ) (V : Config4 L T) (g : Site4 L T → SU2) (F : Fun (Link4 L T))
    (inv : ∀ U, F (gaugeTransform4 g U) = F U) :
    gibbsExpect (frozen w V) (fibre F (into L T) V) =
      gibbsExpect (frozen w (gaugeTransform4 g V)) (fibre F (into L T) (gaugeTransform4 g V)) := by
  let l : Moving L T → SU2 := fun e => g e.1.1
  let r : Moving L T → SU2 := fun e => (g (stepSite4 e.1.1 e.1.2))⁻¹
  have lift : ∀ u : Moving L T → SU2, Function.extend (into L T) (piMulEquiv l r u) (gaugeTransform4 g V) =
      gaugeTransform4 g (Function.extend (into L T) u V) := fun u => by
    funext e
    by_cases he : ∃ d, into L T d = e
    · obtain ⟨d, rfl⟩ := he
      rw [(into L T).injective.extend_apply]
      change _ = g _ * Function.extend (into L T) u V (into L T d) * _
      rw [(into L T).injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ he]
      change _ = g _ * Function.extend (into L T) u V e * _
      rw [Function.extend_apply' _ _ _ he]
      rfl
  have act : ∀ u, frozen w (gaugeTransform4 g V) (piMulEquiv l r u) = frozen w V u := fun u => by
    change action w _ = action w _
    rw [lift, action_apply, action_apply]
    simp only [trace_gauge]
  have obs : ∀ u, fibre F (into L T) (gaugeTransform4 g V) (piMulEquiv l r u) = fibre F (into L T) V u := fun u => by
    change F _ = F _
    rw [lift, inv]
  have mp := measurePreserving_piHaar_mul l r
  have part : gibbsPartition (frozen w V) = gibbsPartition (frozen w (gaugeTransform4 g V)) := by
    unfold gibbsPartition gibbsWeight
    rw [← mp.integral_comp' fun u => Real.exp (frozen w (gaugeTransform4 g V) u)]
    simp only [act]
  unfold gibbsExpect
  rw [part]
  congr 1
  unfold gibbsWeight
  rw [← mp.integral_comp' fun u => fibre F (into L T) (gaugeTransform4 g V) u *
    Real.exp (frozen w (gaugeTransform4 g V) u)]
  simp only [act, obs]

lemma frozen_congr {w : Plaq L T → ℝ} {V V' : Config4 L T}
    (h : ∀ q ∈ plaqs L T, w q ≠ 0 → ∀ e ∈ edges q, e.2 = 3 → V e = V' e) : frozen w V = frozen w V' := by
  ext u
  change ∑ q ∈ plaqs L T, _ = ∑ q ∈ plaqs L T, _
  refine sum_congr rfl fun q hq => ?_
  by_cases h0 : w q = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    refine trace_congr fun e he => ?_
    by_cases h3 : e.2 = 3
    · have out : ¬∃ d, into L T d = e := fun ⟨d, hd⟩ => d.2 ((congrArg Prod.snd hd).trans h3)
      rw [Function.extend_apply' _ _ _ out, Function.extend_apply' _ _ _ out]
      exact h q hq h0 e he h3
    · rw [show e = into L T ⟨e, h3⟩ from rfl, (into L T).injective.extend_apply, (into L T).injective.extend_apply]

lemma origin_congr {V V' : Config4 L T} (h : ∀ e ∈ support L T, e.2 = 3 → V e = V' e) :
    fibre (origin L T) (into L T) V = fibre (origin L T) (into L T) V' := by
  ext u
  change (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, trace (base L T, p) _ = (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, _
  congr 1
  refine sum_congr rfl fun p hp => trace_congr fun e he => ?_
  by_cases h3 : e.2 = 3
  · have out : ¬∃ d, into L T d = e := fun ⟨d, hd⟩ => d.2 ((congrArg Prod.snd hd).trans h3)
    rw [Function.extend_apply' _ _ _ out, Function.extend_apply' _ _ _ out]
    exact h e (mem_biUnion.mpr ⟨p, hp, he⟩) h3
  · rw [show e = into L T ⟨e, h3⟩ from rfl, (into L T).injective.extend_apply, (into L T).injective.extend_apply]

end Gauge

section Box

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma cube_time {K : ℕ} (hKT : 2 * K + 1 ≤ T) {q : Plaq L T} (hq : q ∈ plaqs L T) {z : SiteZ4}
    (hz : projPeriodic L T z = q.1) (hc : isCubePlaq K z q.2) {e : Link4 L T} (he : e ∈ edges q) (h3 : e.2 = 3) :
    finSuccMod e.1.2.2.2 ≠ intModFin T (-K) := by
  have ν3 : q.2.2 = 3 := by
    simp only [edges, plaqLinks4, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    exacts [absurd h3 (first_ne hq), h3, absurd h3 (first_ne hq), h3]
  have time : e.1.2.2.2 = intModFin T z.2.2.2 := by
    have h0 : q.1.2.2.2 = intModFin T z.2.2.2 := by rw [← hz]; rfl
    simp only [edges, plaqLinks4, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact h0
    · rw [← h0]
      have : ∀ μ : Fin 4, μ ≠ 3 → ∀ x : Site4 L T, (stepSite4 x μ).2.2.2 = x.2.2.2 := fun μ hμ x => by
        fin_cases μ <;> first | rfl | exact absurd rfl hμ
      exact this _ (first_ne hq) _
    · exact absurd h3 (first_ne hq)
    · exact h0
  rw [time, ← intModFin_add_one]
  intro eq
  have b0 := ((siteZ4Norm_le_iff _ _).mp hc.1).2.2.2
  have b1 := hc.2.2
  rw [ν3] at b1
  have b2 : (z.2.2.2 + 1).natAbs ≤ K := ((siteZ4Norm_le_iff _ _).mp b1).2.2.2
  have := intModFin_inj_on_ball hKT b2 (by simp) eq
  omega

lemma support_cube {K : ℕ} (hK : 1 ≤ K) (hKT : 2 * K + 1 ≤ T) {e : Link4 L T} (he : e ∈ support L T) (h3 : e.2 = 3) :
    finSuccMod e.1.2.2.2 ≠ intModFin T (-K) := by
  obtain ⟨p, hp, hl⟩ := mem_biUnion.mp he
  have small : siteZ4Norm (0, 0, 0, 0) = 0 := rfl
  refine cube_time hKT (q := (base L T, p)) (z := (0, 0, 0, 0)) (mem_plaqs.mpr hp) rfl
    ⟨by rw [small]; exact Nat.zero_le _, ?_, ?_⟩ hl h3
  · exact (siteZ4Norm_stepSiteZ4_le _ _).trans (by rw [small]; omega)
  · exact (siteZ4Norm_stepSiteZ4_le _ _).trans (by rw [small]; omega)

theorem cube_constant {K : ℕ} (hK : 1 ≤ K) (hKT : 2 * K + 1 ≤ T) (x : ℝ) (V : Config4 L T) :
    gibbsExpect (frozen (cubeWeight L T K x) V) (fibre (origin L T) (into L T) V) =
      gibbsExpect (action (cubeWeight L T K x)) (origin L T) := by
  classical
  have same : ∀ V : Config4 L T, gibbsExpect (frozen (cubeWeight L T K x) V) (fibre (origin L T) (into L T) V) =
      gibbsExpect (frozen (cubeWeight L T K x) 1) (fibre (origin L T) (into L T) 1) := fun V => by
    set s := intModFin T (-K)
    rw [frozen_gauge _ V (straight V s) _ (origin_gauge _)]
    have flat : ∀ e : Link4 L T, e.2 = 3 → finSuccMod e.1.2.2.2 ≠ s → gaugeTransform4 (straight V s) V e = (1 : Config4 L T) e :=
      fun e h3 hs => by
        obtain ⟨y, μ⟩ := e
        obtain rfl : μ = 3 := h3
        exact straight_time V s y hs
    rw [frozen_congr (V' := 1), origin_congr (V' := 1)]
    · exact fun e he h3 => flat e h3 (support_cube hK hKT he h3)
    · intro q hq hw e he h3
      refine flat e h3 ?_
      unfold cubeWeight at hw
      obtain ⟨c, h1, h2⟩ := by_contra fun hh => hw (ite_eq_right hh)
      exact cube_time hKT hq h1 h2 he h3
  have total := expect_near_of_fibres (action (cubeWeight L T K x)) (origin L T) (into L T) (e := 0) fun V => by
    rw [show fibre (action (cubeWeight L T K x)) (into L T) V = frozen (cubeWeight L T K x) V from rfl, same V, sub_self,
      abs_zero]
  rw [same V]
  linarith [abs_nonpos_iff.mp total]

theorem frozen_near_cube {β l₀ l₁ t₀ t₁ : ℝ} (P : Prices β l₀ l₁ t₀ t₁) : NearCube β := by
  classical
  obtain ⟨a, C, ha, hC, sw⟩ := frozen_switch P
  refine ⟨a, 30 * C, ha, by positivity, ?_⟩
  intro L T K _ _ hK hKL hKT x hx0 hx1
  set D := (plaqs L T).filter fun q => cubeWeight L T K x q ≠ x
  have far : ∀ q ∈ D, ∀ e ∈ edges q, K - 1 ≤ siteDist4 (base L T) e.1 := fun q hq e he =>
    cubeWeight_far (mem_filter.mp hq).1 (mem_filter.mp hq).2 he
  have cw := cubeWeight_cases (L := L) (T := T) K x
  have main : ∀ V, _ := fun V => sw L T (by omega) (by omega) V (base L T) (origin L T) (support L T) (K - 1) abs_origin_le
    (fun e he U u => origin_indep he U u) (fun e he => support_near he) D (filter_subset _ _) far
    (fun q => if q ∈ plaqs L T then x else cubeWeight L T K x q) (cubeWeight L T K x)
    (fun q => by split_ifs <;> rcases cw q with h | h <;> simp [h, hx0])
    (fun q => by split_ifs <;> rcases cw q with h | h <;> simp [h, hx1, hx0.trans hx1])
    (fun q => by rcases cw q with h | h <;> simp [h, hx0])
    (fun q => by rcases cw q with h | h <;> simp [h, hx1, hx0.trans hx1])
    (fun q hq => by
      split_ifs with hm
      · by_contra hne
        exact hq (mem_filter.mpr ⟨hm, fun h => hne h.symm⟩)
      · rfl)
  simp only [cube_constant hK hKT, cube_expect hK hKL hKT] at main
  have total := expect_near_of_fibres _ (origin L T) (into L T) main
  have full : gibbsExpect (action fun q : Plaq L T => if q ∈ plaqs L T then x else cubeWeight L T K x q)
      (origin L T) = meanRect L L L T x := full_expect fun q hq => ite_eq_left hq
  rw [full] at total
  refine total.trans ?_
  have ai : 0 ≤ a⁻¹ ^ (K - 1) := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  have cD : (D.card : ℝ) ≤ 6 * ((L : ℝ) ^ 3 * T) := by
    have h1 : D.card ≤ (plaqs L T).card := card_filter_le _ _
    have h2 : (plaqs L T).card = L * (L * (L * T)) * 6 := by
      unfold plaqs
      rw [card_product, card_univ]
      have : (plaqPairs4).card = 6 := by decide
      rw [this]
      simp [Fintype.card_prod]
    have h3 : (D.card : ℝ) ≤ ((L * (L * (L * T)) * 6 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
    push_cast at h3
    calc (D.card : ℝ) ≤ L * (L * (L * T)) * 6 := h3
      _ = _ := by ring
  have cS : √((support L T).card : ℝ) ≤ 5 := by
    rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_le_sqrt ?_
    have h : ((support L T).card : ℝ) ≤ 24 := by exact_mod_cast card_support_le (L := L) (T := T)
    linarith
  have t1 : C * √((support L T).card : ℝ) * a⁻¹ ^ (K - 1) ≤ C * 5 * a⁻¹ ^ (K - 1) := by gcongr
  calc (D.card : ℝ) * (C * √((support L T).card : ℝ) * a⁻¹ ^ (K - 1))
      ≤ 6 * ((L : ℝ) ^ 3 * T) * (C * 5 * a⁻¹ ^ (K - 1)) := mul_le_mul cD t1 (by positivity) (by positivity)
    _ = _ := by ring

lemma near_cube_mono {β x : ℝ} (h : NearCube β) (hx : x ≤ β) : NearCube x := by
  obtain ⟨a, C, ha, hC, near⟩ := h
  exact ⟨a, C, ha, hC, fun L T K _ _ hK hL hT y h0 h1 => near L T K hK hL hT y h0 (h1.trans hx)⟩

end Box

end Results.YMSquareBound
