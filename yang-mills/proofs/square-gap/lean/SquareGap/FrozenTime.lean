module

public import SquareGap.CostDecay
public import SquareGap.FieldClasses
public import SquareGap.PairLoss
public import SquareGap.StapleField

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

section Fibres

variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J]

lemma extend_extend (ι : I ↪ E) (κ : J ↪ I) (V : E → SU2) (U : I → SU2) (u : J → SU2) :
    Function.extend ι (Function.extend κ u U) V = Function.extend (κ.trans ι) u (Function.extend ι U V) := by
  funext e
  by_cases he : ∃ i, ι i = e
  · obtain ⟨i, rfl⟩ := he
    rw [ι.injective.extend_apply]
    by_cases hi : ∃ j, κ j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [κ.injective.extend_apply]
      exact ((κ.trans ι).injective.extend_apply u _ j).symm
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply', ι.injective.extend_apply]
      rintro ⟨j, hj⟩; exact hi ⟨j, ι.injective hj⟩
  · rw [Function.extend_apply' _ _ _ he, Function.extend_apply', Function.extend_apply' _ _ _ he]
    rintro ⟨j, hj⟩; exact he ⟨κ j, hj⟩

lemma fibre_fibre (S : Fun E) (ι : I ↪ E) (κ : J ↪ I) (V : E → SU2) (U : I → SU2) :
    fibre (fibre S ι V) κ U = fibre S (κ.trans ι) (Function.extend ι U V) := by
  ext u
  exact congrArg S (extend_extend ι κ V U u)

end Fibres

section Frozen

variable {L T : ℕ} [NeZero L] [NeZero T]

abbrev Moving (L T : ℕ) : Type := {e : Link4 L T // e.2 ≠ 3}

def into (L T : ℕ) : Moving L T ↪ Link4 L T := Function.Embedding.subtype _

def frozen (w : Plaq L T → ℝ) (V : Config4 L T) : Fun (Moving L T) := fibre (action w) (into L T) V

def part (q : Plaq L T) : Finset (Moving L T) := univ.filter fun e => e.1 ∈ edges q

lemma mem_part {q : Plaq L T} {e : Moving L T} : e ∈ part q ↔ e.1 ∈ edges q := by simp [part]

lemma card_part_le (q : Plaq L T) : (part q).card ≤ 4 := by
  refine le_trans ?_ (card_plaqLinks4_le q.1 q.2.1 q.2.2)
  exact card_le_card_of_injOn (fun e => e.1) (fun e he => mem_part.mp he) fun _ _ _ _ h => Subtype.ext h

lemma lt_of_mem {q : Plaq L T} (hq : q ∈ plaqs L T) : q.2.1 < q.2.2 := (mem_filter.mp (mem_plaqs.mp hq)).2

lemma first_ne {q : Plaq L T} (hq : q ∈ plaqs L T) : q.2.1 ≠ 3 := fun h => by
  have := lt_of_mem hq
  rw [h, Fin.lt_def] at this
  have := q.2.2.isLt
  omega

def four (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) (h : q.2.2 ≠ 3) : Fin 4 ↪ Moving L T where
  toFun i := ⟨corner hL hT q hq i, by
    have h1 := first_ne hq
    fin_cases i
    exacts [h1, h, h1, h]⟩
  inj' i j hij := (corner hL hT q hq).injective (congrArg Subtype.val hij)

lemma map_four (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) (h : q.2.2 ≠ 3) :
    univ.map (four hL hT q hq h) = part q := by
  ext e
  rw [mem_part, ← map_corner hL hT q hq]
  simp only [Finset.mem_map, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

def sides : Fin 2 ↪ Fin 4 := ⟨![0, 2], by decide⟩

def two (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) : Fin 2 ↪ Moving L T where
  toFun i := ⟨corner hL hT q hq (sides i), by
    have h1 := first_ne hq
    fin_cases i
    exacts [h1, h1]⟩
  inj' i j hij := sides.injective ((corner hL hT q hq).injective (congrArg Subtype.val hij))

lemma map_two (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) (h : q.2.2 = 3) :
    univ.map (two hL hT q hq) = part q := by
  ext e
  rw [mem_part, ← map_corner hL hT q hq]
  simp only [Finset.mem_map, mem_univ, true_and]
  constructor
  · exact fun ⟨i, hi⟩ => ⟨sides i, congrArg Subtype.val hi⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact ⟨0, Subtype.ext hi⟩
    · exact absurd (by rw [← hi]; exact h) e.2
    · exact ⟨1, Subtype.ext hi⟩
    · exact absurd (by rw [← hi]; exact h) e.2

lemma frozen_decoupled {w : Plaq L T → ℝ} (V : Config4 L T) {e f : Moving L T} (hef : e ≠ f)
    (h : ∀ q ∈ plaqs L T, ¬ (e ∈ part q ∧ f ∈ part q)) : Decoupled (frozen w V) e f := by
  have main := decoupled (w := w) (e := e.1) (f := f.1) (fun hh => hef (Subtype.ext hh)) fun q hq hh =>
    h q hq ⟨mem_part.mpr hh.1, mem_part.mpr hh.2⟩
  intro U u u' v v'
  have lift : ∀ x y : SU2, frozen w V (Function.update (Function.update U e x) f y) =
      action w (Function.update (Function.update (Function.extend (into L T) U V) e.1 x) f.1 y) := fun x y => by
    change action w _ = _
    congr 1
    rw [show e.1 = into L T e from rfl, show f.1 = into L T f from rfl, extend_update, extend_update]
  simp only [lift]
  exact main _ _ _ _ _

lemma through_time (e : Moving L T) :
    (univ.filter fun q : ↥(plaqs L T) => e.1 ∈ edges q.1 ∧ q.1.2.2 = 3).card ≤ 2 := by
  have sub : ((univ.filter fun q : ↥(plaqs L T) => e.1 ∈ edges q.1 ∧ q.1.2.2 = 3).map (Function.Embedding.subtype _)) ⊆
      ({(e.1.1, (e.1.2, 3)), (backSite4 e.1.1 3, (e.1.2, 3))} : Finset (Plaq L T)) := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨h1, h2⟩ := (mem_filter.mp hr).2
    have inc := mem_incidentPlaqs4_of_mem_plaqLinks4 (mem_plaqs.mp r.2) h1
    simp only [incidentPlaqs4, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at inc
    obtain ⟨γ, hγ, hh⟩ := inc
    have lt : e.1.2 < 3 := lt_of_le_of_ne (Fin.le_last _) e.2
    have γ3 : γ = 3 := by
      by_contra hne
      rcases hh with hh | hh <;> split_ifs at hh with hc <;> rw [Prod.ext_iff] at hh <;>
        rw [show r.1.2 = _ from hh.2] at h2
      exacts [hne h2, e.2 h2, hne h2, e.2 h2]
    subst γ3
    simp only [lt, ↓reduceIte] at hh
    simpa using hh
  rw [← card_map (Function.Embedding.subtype _)]
  exact (card_le_card sub).trans card_le_two

lemma through_space (e : Moving L T) :
    (univ.filter fun q : ↥(plaqs L T) => e.1 ∈ edges q.1 ∧ q.1.2.2 ≠ 3).card ≤ 4 := by
  set turn : Fin 4 → Fin 4 × Fin 4 := fun γ => if e.1.2 < γ then (e.1.2, γ) else (γ, e.1.2)
  have sub : ((univ.filter fun q : ↥(plaqs L T) => e.1 ∈ edges q.1 ∧ q.1.2.2 ≠ 3).map (Function.Embedding.subtype _)) ⊆
      (univ.filter fun γ : Fin 4 => γ ≠ e.1.2 ∧ γ ≠ 3).biUnion fun γ =>
        ({(e.1.1, turn γ), (backSite4 e.1.1 γ, turn γ)} : Finset (Plaq L T)) := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨h1, h2⟩ := (mem_filter.mp hr).2
    have inc := mem_incidentPlaqs4_of_mem_plaqLinks4 (mem_plaqs.mp r.2) h1
    simp only [incidentPlaqs4, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at inc
    obtain ⟨γ, hγ, hh⟩ := inc
    have lt : e.1.2 < 3 := lt_of_le_of_ne (Fin.le_last _) e.2
    refine mem_biUnion.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, hγ, fun h3 => h2 ?_⟩, ?_⟩
    · subst h3
      simp only [lt, ↓reduceIte] at hh
      rcases hh with hh | hh <;> exact congrArg (fun z : Plaq L T => z.2.2) hh
    · simp only [mem_insert, mem_singleton]; exact hh
  rw [← card_map (Function.Embedding.subtype _)]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have count : (univ.filter fun γ : Fin 4 => γ ≠ e.1.2 ∧ γ ≠ 3).card = 2 := by
    have : ∀ α : Fin 4, α ≠ 3 → (univ.filter fun γ : Fin 4 => γ ≠ α ∧ γ ≠ 3).card = 2 := by decide
    exact this _ e.2
  calc _ ≤ ∑ _γ ∈ univ.filter (fun γ : Fin 4 => γ ≠ e.1.2 ∧ γ ≠ 3), 2 := sum_le_sum fun _ _ => card_le_two
    _ = 4 := by rw [sum_const, count]; rfl

instance through_part (e : Moving L T) : DecidablePred fun q : ↥(plaqs L T) => e ∈ part q.1 := fun q =>
  Finset.decidableMem e (part q.1)

lemma exact_counts (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Moving L T) :
    ((plaqs L T).filter fun q => e.1 ∈ edges q ∧ q.2.2 ≠ 3).card = 4 ∧
      ((plaqs L T).filter fun q => e.1 ∈ edges q ∧ q.2.2 = 3).card = 2 := by
  have six : ((plaqs L T).filter fun q => e.1 ∈ edges q).card = 6 := Results.YMLangevinGap.card_through hL hT e.1
  have move : ∀ P : Plaq L T → Prop, ∀ [DecidablePred P], ((plaqs L T).filter P).card =
      (univ.filter fun q : ↥(plaqs L T) => P q.1).card := fun P _ => by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext q
    simp only [mem_filter, Finset.mem_map, mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right]
    tauto
  have t := through_time e
  have s := through_space e
  rw [← move fun q => e.1 ∈ edges q ∧ q.2.2 = 3] at t
  rw [← move fun q => e.1 ∈ edges q ∧ q.2.2 ≠ 3] at s
  have sum : ((plaqs L T).filter fun q => e.1 ∈ edges q ∧ q.2.2 = 3).card +
      ((plaqs L T).filter fun q => e.1 ∈ edges q ∧ q.2.2 ≠ 3).card = 6 := by
    rw [← six, ← filter_filter, ← filter_filter]
    exact card_filter_add_card_filter_not _
  omega

structure Prices (β l₀ l₁ t₀ t₁ : ℝ) : Prop where
  β0 : 0 ≤ β
  β1 : β ≤ 1
  l₀0 : 0 ≤ l₀
  l₁0 : 0 ≤ l₁
  t₁0 : 0 ≤ t₁
  ratio : 5 * t₁ ≤ 7 * l₁
  square : ∀ (b : ℝ) (h : Fin 4 → Fin 4 → ℝ), 0 ≤ b → b ≤ β → (∀ i, √(qnormSq (h i)) ≤ 5 * β) →
    HasLoss (squareAction b h) fun i => l₀ + l₁ * qnormSq (h i)
  time : ∀ b ρ : ℝ, 0 ≤ b → b ≤ β → 0 ≤ ρ → ρ ≤ 5 * β → b * cap (max (ρ - b) 0) ≤ t₀ - t₁ * ρ ^ 2
  total : 4 * (l₀ + 25 * l₁ * β ^ 2) + 2 * (t₀ - 25 * t₁ * β ^ 2) < 1

def spend (l₀ l₁ t₀ t₁ β : ℝ) : ℝ := 4 * (l₀ + 25 * l₁ * β ^ 2) + 2 * (t₀ - 25 * t₁ * β ^ 2)

def price (l₀ l₁ t₀ t₁ : ℝ) (q : Plaq L T) (x : ℝ) : ℝ := if q.2.2 = 3 then t₀ - t₁ * x else l₀ + l₁ * x

lemma continuous_price (l₀ l₁ t₀ t₁ : ℝ) (q : Plaq L T) : Continuous (price l₀ l₁ t₀ t₁ q) := by
  unfold price
  split_ifs
  · exact continuous_const.sub (continuous_const.mul continuous_id)
  · exact continuous_const.add (continuous_const.mul continuous_id)

lemma continuous_qnormSq : Continuous fun v : Fin 4 → ℝ => qnormSq v := by unfold qnormSq qdot; fun_prop

def toll (l₀ l₁ t₀ t₁ : ℝ) (w : Plaq L T → ℝ) (V : Config4 L T) (q : Plaq L T) (e : Moving L T) : Fun (Moving L T) :=
  ⟨fun U => price l₀ l₁ t₀ t₁ q (qnormSq (field w q e.1 (Function.extend (into L T) U V))),
    (continuous_price l₀ l₁ t₀ t₁ q).comp (continuous_qnormSq.comp ((continuous_field w q e.1).comp
      (continuous_extend (into L T) V)))⟩

section Local

variable {β l₀ l₁ t₀ t₁ : ℝ} (P : Prices β l₀ l₁ t₀ t₁) {w : Plaq L T → ℝ} (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ β)

include P hw0 hw1

lemma toll_nonneg (hL : 3 ≤ L) (hT : 3 ≤ T) (V : Config4 L T) {q : Plaq L T} (hq : q ∈ plaqs L T) {e : Moving L T}
    (he : e ∈ part q) (U : Moving L T → SU2) : 0 ≤ toll l₀ l₁ t₀ t₁ w V q e U := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  change 0 ≤ price l₀ l₁ t₀ t₁ q (qnormSq (field w q e.1 (Function.extend (into L T) U V)))
  set W := Function.extend (into L T) U V
  have hm := mem_part.mp he
  rw [← map_corner hL2 hT2 q hq, Finset.mem_map] at hm
  obtain ⟨i, -, hi⟩ := hm
  have size := (fibre_field hL hT hw0 hw1 hq W).1 i
  rw [hi] at size
  have r0 := Real.sqrt_nonneg (qnormSq (field w q e.1 W))
  have r2 := Real.sq_sqrt (qnormSq_nonneg (field w q e.1 W))
  unfold price
  split_ifs
  · have := P.time 0 _ le_rfl P.β0 r0 size
    rw [zero_mul, r2] at this
    exact this
  · exact add_nonneg P.l₀0 (mul_nonneg P.l₁0 (qnormSq_nonneg _))

theorem space_close (hL : 3 ≤ L) (hT : 3 ≤ T) (V : Config4 L T) {q : Plaq L T} (hq : q ∈ plaqs L T) (h : q.2.2 ≠ 3)
    (F : Fun (Moving L T)) : 0 ≤ ∑ e ∈ part q, ∑ f ∈ (part q).erase e,
      (heatBath (frozen w V)).form ((heatBath (frozen w V)).rest e F) ((heatBath (frozen w V)).rest f F) +
        ∑ e ∈ part q, charge (frozen w V) (toll l₀ l₁ t₀ t₁ w V q e) F e := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  set ι := four hL2 hT2 q hq h
  have down : ι.trans (into L T) = corner hL2 hT2 q hq := rfl
  have main := loss_of_fibres (frozen w V) ι (fun i => toll l₀ l₁ t₀ t₁ w V q (ι i)) (fun i u U => ?_) (fun U => ?_) F
  · rw [← map_four hL2 hT2 q hq h, sum_map, sum_map]
    simp_rw [← map_erase, sum_map]
    exact main
  · change price _ _ _ _ q (qnormSq (field w q (corner hL2 hT2 q hq i) _)) =
      price _ _ _ _ q (qnormSq (field w q (corner hL2 hT2 q hq i) _))
    rw [extend_extend, down, (fibre_field hL hT hw0 hw1 hq _).2.1 u i]
  · obtain ⟨size, -, c, eq⟩ := fibre_field hL hT hw0 hw1 hq (Function.extend (into L T) U V)
    have same : fibre (frozen w V) ι U = fibre (action w) (corner hL2 hT2 q hq) (Function.extend (into L T) U V) := by
      unfold frozen; rw [fibre_fibre]; rfl
    rw [same]
    refine ((P.square (w q) _ (hw0 q) (hw1 q) size).shift eq).mono fun i => le_of_eq ?_
    change _ = price _ _ _ _ q _
    unfold price; rw [ite_eq_right h]; rfl

theorem time_close (hL : 3 ≤ L) (hT : 3 ≤ T) (V : Config4 L T) {q : Plaq L T} (hq : q ∈ plaqs L T) (h : q.2.2 = 3)
    (F : Fun (Moving L T)) : 0 ≤ ∑ e ∈ part q, ∑ f ∈ (part q).erase e,
      (heatBath (frozen w V)).form ((heatBath (frozen w V)).rest e F) ((heatBath (frozen w V)).rest f F) +
        ∑ e ∈ part q, charge (frozen w V) (toll l₀ l₁ t₀ t₁ w V q e) F e := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  set ι := two hL2 hT2 q hq
  have down : ι.trans (into L T) = sides.trans (corner hL2 hT2 q hq) := rfl
  have lift : ∀ (u : Fin 2 → SU2) (W : Config4 L T), Function.extend (sides.trans (corner hL2 hT2 q hq)) u W =
      Function.extend (corner hL2 hT2 q hq) (Function.extend sides u fun i => W (corner hL2 hT2 q hq i)) W := fun u W => by
    rw [extend_extend, extend_self]
  have main := loss_of_fibres (frozen w V) ι (fun i => toll l₀ l₁ t₀ t₁ w V q (ι i)) (fun i u U => ?_) (fun U => ?_) F
  · rw [← map_two hL2 hT2 q hq h, sum_map, sum_map]
    simp_rw [← map_erase, sum_map]
    exact main
  · change price _ _ _ _ q (qnormSq (field w q (corner hL2 hT2 q hq (sides i)) _)) =
      price _ _ _ _ q (qnormSq (field w q (corner hL2 hT2 q hq (sides i)) _))
    rw [extend_extend, down, lift, (fibre_field hL hT hw0 hw1 hq _).2.1 _ (sides i)]
  · set W := Function.extend (into L T) U V
    obtain ⟨size, -, c, eq⟩ := fibre_field hL hT hw0 hw1 hq W
    set v : Fin 4 → Fin 4 → ℝ := fun i => field w q (corner hL2 hT2 q hq i) W
    have same : fibre (frozen w V) ι U =
        fibre (fibre (action w) (corner hL2 hT2 q hq) W) sides fun i => W (corner hL2 hT2 q hq i) := by
      unfold frozen
      rw [fibre_fibre, fibre_fibre, extend_self]
      rfl
    rw [same]
    have b1 : w q ≤ 1 := (hw1 q).trans P.β1
    have base := pair_loss (hw0 q) (k := fun m => max (√(qnormSq (v (sides m))) - w q) 0) (fun _ => le_max_right _ _)
      (root_lt (hw0 q) b1) (h := v) sides (fun m => gate le_rfl le_rfl) fun i => W (corner hL2 hT2 q hq i)
    refine (base.shift fun u => eq _).mono fun m => ?_
    have r2 := Real.sq_sqrt (qnormSq_nonneg (v (sides m)))
    have := P.time (w q) _ (hw0 q) (hw1 q) (Real.sqrt_nonneg _) (size (sides m))
    rw [r2] at this
    refine this.trans (le_of_eq ?_)
    change _ = price _ _ _ _ q _
    unfold price; rw [ite_eq_left h]; rfl

theorem toll_total (hL : 3 ≤ L) (hT : 3 ≤ T) (V : Config4 L T) (e : Moving L T) (U : Moving L T → SU2) :
    ∑ q ∈ univ.filter (fun q : ↥(plaqs L T) => e ∈ part q.1), toll l₀ l₁ t₀ t₁ w V q.1 e U ≤ spend l₀ l₁ t₀ t₁ β := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  set W := Function.extend (into L T) U V
  set A := (plaqs L T).filter fun q => e.1 ∈ edges q ∧ q.2.2 ≠ 3
  set D := (plaqs L T).filter fun q => e.1 ∈ edges q ∧ q.2.2 = 3
  obtain ⟨cA, cD⟩ := exact_counts hL2 hT2 e
  have dis : Disjoint A D := disjoint_filter.mpr fun q _ h1 h2 => h1.2 h2.2
  have all : A ∪ D = (plaqs L T).filter fun q => e.1 ∈ edges q := by
    ext q; simp only [A, D, mem_union, mem_filter]; tauto
  have whole : ∑ q ∈ A ∪ D, arm w q e.1 W = ∑ q ∈ plaqs L T, arm w q e.1 W := by
    rw [all]
    exact sum_filter_of_ne fun q _ hne => by by_contra hh; exact hne (arm_out hh W)
  have rest : ∀ q ∈ plaqs L T, field w q e.1 W = ∑ r ∈ A ∪ D, arm w r e.1 W - arm w q e.1 W := fun q hq => by
    rw [whole, ← add_sum_erase _ _ hq, add_sub_cancel_left]; rfl
  have le : ∀ q ∈ A ∪ D, qnormSq (arm w q e.1 W) ≤ β ^ 2 := fun q hq => by
    rw [all, mem_filter] at hq
    rw [(arm_spec hL2 hT2 hq.1 hq.2 W).2]
    exact pow_le_pow_left₀ (hw0 q) (hw1 q) 2
  have big : ∀ q ∈ A, qnormSq (∑ r ∈ A ∪ D, arm w r e.1 W - arm w q e.1 W) ≤ 25 * β ^ 2 := fun q hq => by
    obtain ⟨hqm, he, -⟩ := mem_filter.mp hq
    rw [← rest q hqm]
    have hm := he
    rw [← map_corner hL2 hT2 q hqm, Finset.mem_map] at hm
    obtain ⟨i, -, hi⟩ := hm
    have size := (fibre_field hL hT hw0 hw1 hqm W).1 i
    rw [hi] at size
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) size 2
    rw [Real.sq_sqrt (qnormSq_nonneg _)] at this
    linarith
  have budget := field_budget dis cA cD (fun q => arm w q e.1 W) (l₀ := l₀) (t₀ := t₀) le P.l₁0 P.t₁0 P.ratio big
  refine le_trans (le_of_eq ?_) budget
  have e1 : ∑ q ∈ univ.filter (fun q : ↥(plaqs L T) => e ∈ part q.1), toll l₀ l₁ t₀ t₁ w V q.1 e U =
      ∑ q ∈ A ∪ D, price l₀ l₁ t₀ t₁ q (qnormSq (field w q e.1 W)) := by
    refine sum_bij (fun q _ => q.1) (fun q hq => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun q hq => ?_) fun q _ => rfl
    · rw [all, mem_filter]; exact ⟨q.2, mem_part.mp (mem_filter.mp hq).2⟩
    · rw [all, mem_filter] at hq
      exact ⟨⟨q, hq.1⟩, mem_filter.mpr ⟨mem_univ _, mem_part.mpr hq.2⟩, rfl⟩
  rw [e1, sum_union dis]
  congr 1
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨hqm, -, h3⟩ := mem_filter.mp hq
    rw [rest q hqm]; unfold price; rw [ite_eq_right h3]
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨hqm, -, h3⟩ := mem_filter.mp hq
    rw [rest q hqm]; unfold price; rw [ite_eq_left h3]

theorem frozen_costs (hL : 3 ≤ L) (hT : 3 ≤ T) (V : Config4 L T) :
    Costs (heatBath (frozen w V)) (fun q : ↥(plaqs L T) => part q.1)
      (fun q e F => if e ∈ part q.1 then charge (frozen w V) (toll l₀ l₁ t₀ t₁ w V q.1 e) F e else 0)
      (spend l₀ l₁ t₀ t₁ β) where
  once e f hef := by
    by_cases h : ∃ q : ↥(plaqs L T), e ∈ part q.1 ∧ f ∈ part q.1
    · left
      obtain ⟨q, hq⟩ := h
      refine ⟨q, hq, fun r h1 h2 => Subtype.ext ?_⟩
      exact plaquette_unique hL hT (mem_plaqs.mp r.2) (mem_plaqs.mp q.2) (fun h => hef (Subtype.ext h))
        (mem_part.mp h1) (mem_part.mp h2) (mem_part.mp hq.1) (mem_part.mp hq.2)
    · right
      exact ⟨fun q h1 h2 => h ⟨q, h1, h2⟩, fun x => (heatBath (frozen w V)).rest_pair_nonneg
        (avg_comm hef (frozen_decoupled V hef fun q hq hh => h ⟨⟨q, hq⟩, hh⟩)) x⟩
  size q := card_part_le q.1
  degree e := by
    refine le_trans ?_ (card_through_le e.1)
    refine card_le_card_of_injOn (fun q => q.1) (fun q h => ?_) fun _ _ _ _ h => Subtype.ext h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    exact ⟨q.2, mem_part.mp h⟩
  nonneg q e F := by
    split_ifs with he
    · exact expect_nonneg _ fun U => mul_nonneg (toll_nonneg P hw0 hw1 hL hT V q.2 he U) (mul_self_nonneg _)
    · exact le_rfl
  close q F := by
    rw [sum_congr rfl fun e he => ite_eq_left he]
    by_cases h : q.1.2.2 = 3
    · exact time_close P hw0 hw1 hL hT V q.2 h F
    · exact space_close P hw0 hw1 hL hT V q.2 h F
  total e F := by
    set S := frozen w V
    set B := heatBath S
    set r := B.rest e F
    set κ := spend l₀ l₁ t₀ t₁ β
    rw [sum_congr rfl fun q hq => ite_eq_left (mem_filter.mp hq).2]
    have one : ∀ H : Fun (Moving L T), gibbsExpect S H = B.form 1 H := fun H =>
      congrArg (gibbsExpect _) (funext fun u => (one_mul _).symm)
    have pos := expect_nonneg S (H := (κ • (r * r) - ∑ q ∈ univ.filter (fun q : ↥(plaqs L T) => e ∈ part q.1),
        toll l₀ l₁ t₀ t₁ w V q.1 e * (r * r) : Fun (Moving L T))) fun U => by
      rw [sub_apply, smul_apply, sum_apply]
      simp only [mul_apply, smul_eq_mul]
      rw [← sum_mul, ← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (toll_total P hw0 hw1 hL hT V e U)) (mul_self_nonneg _)
    rw [one, map_sub, map_smul, map_sum, smul_eq_mul, ← one] at pos
    simp only [← one] at pos
    exact sub_nonneg.mp pos

end Local

end Frozen

end Results.YMSquareBound
