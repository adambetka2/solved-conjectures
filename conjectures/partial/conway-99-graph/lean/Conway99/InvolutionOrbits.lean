module

public import Conway99.FreeChart
public import Conway99.Involutions

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

structure InvolutionData (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ) : Prop where
  symmP : ∀ a b, P a b = P b a
  symmX : ∀ a b, X a b = X b a
  leP : ∀ a b, P a b ≤ 1
  leX : ∀ a b, X a b ≤ 1
  ler : ∀ a, r a ≤ 1
  diagP : ∀ a, P a a = 0
  diagX : ∀ a, X a a = r a
  row : ∀ a, ∑ c, (P a c + X a c) + r a = 14
  sumr : ∑ a, r a = 7
  quadP : ∀ a b, ∑ c, (P a c * P c b + X a c * X c b) + P a b + r a * r b =
    2 + if a = b then 12 else 0
  quadX : ∀ a b, ∑ c, (P a c * X c b + X a c * P c b) + X a b + r a * r b = 2
  cross : ∀ b, ∑ c, (r c * P c b + r c * X c b) + r b = 2

theorem InvolutionData.signed {P X : Fin 49 → Fin 49 → ℕ} {r : Fin 49 → ℕ}
    (h : InvolutionData P X r) (a b : Fin 49) :
    ∑ c, ((P a c : ℤ) - X a c) * ((P c b : ℤ) - X c b) + ((P a b : ℤ) - X a b) =
      if a = b then 12 else 0 := by
  have e1 := congrArg (Nat.cast : ℕ → ℤ) (h.quadP a b)
  have e2 := congrArg (Nat.cast : ℕ → ℤ) (h.quadX a b)
  push_cast at e1 e2
  have e3 : ∑ c, ((P a c : ℤ) - X a c) * ((P c b : ℤ) - X c b) =
      ∑ c, ((P a c : ℤ) * P c b + (X a c : ℤ) * X c b) -
        ∑ c, ((P a c : ℤ) * X c b + (X a c : ℤ) * P c b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e3]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte] at e1 ⊢
    rw [hab] at e2
    linarith
  · simp only [hab, ↓reduceIte] at e1 ⊢
    linarith

structure SignedData (S : Fin 49 → Fin 49 → ℤ) : Prop where
  symm : ∀ a b, S a b = S b a
  entry : ∀ a b, S a b = 0 ∨ S a b = 1 ∨ S a b = -1
  diag : ∀ a, S a a = 0 ∨ S a a = -1
  card_diag : (Finset.univ.filter fun a => S a a = -1).card = 7
  special : ∀ a b, a ≠ b → S a a = -1 → S b b = -1 → S a b = 0
  quad : ∀ a b, ∑ c, S a c * S c b + S a b = if a = b then 12 else 0

theorem InvolutionData.signedData {P X : Fin 49 → Fin 49 → ℕ} {r : Fin 49 → ℕ}
    (h : InvolutionData P X r) : SignedData fun a b => (P a b : ℤ) - X a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    show (P a b : ℤ) - X a b = (P b a : ℤ) - X b a
    rw [h.symmP a b, h.symmX a b]
  · intro a b
    have h1 := h.leP a b
    have h2 := h.leX a b
    show (P a b : ℤ) - X a b = 0 ∨ (P a b : ℤ) - X a b = 1 ∨ (P a b : ℤ) - X a b = -1
    omega
  · intro a
    have h1 := h.diagP a
    have h2 := h.diagX a
    have h3 := h.ler a
    show (P a a : ℤ) - X a a = 0 ∨ (P a a : ℤ) - X a a = -1
    omega
  · have hset : (Finset.univ.filter fun a : Fin 49 => (P a a : ℤ) - X a a = -1) =
        Finset.univ.filter fun a : Fin 49 => r a = 1 := by
      ext a
      have h1 := h.diagP a
      have h2 := h.diagX a
      have h3 := h.ler a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    show (Finset.univ.filter fun a : Fin 49 => (P a a : ℤ) - X a a = -1).card = 7
    rw [hset, Finset.card_filter, ← h.sumr]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 := h.ler a
    by_cases h1 : r a = 1
    · simp [h1]
    · have h0 : r a = 0 := by omega
      simp [h0]
  · intro a b hab ha hb
    have ha' : r a = 1 := by
      have h1 := h.diagP a
      have h2 := h.diagX a
      have h3 : (P a a : ℤ) - X a a = -1 := ha
      omega
    have hb' : r b = 1 := by
      have h1 := h.diagP b
      have h2 := h.diagX b
      have h3 : (P b b : ℤ) - X b b = -1 := hb
      omega
    have hpair : ∀ f : Fin 49 → ℕ, f a + f b ≤ ∑ c, f c := by
      intro f
      rw [← Finset.sum_pair hab]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hqP := h.quadP a b
    have hqX := h.quadX a b
    rw [ha', hb'] at hqP hqX
    simp only [hab, ↓reduceIte] at hqP
    have h1 := hpair fun c => P a c * P c b + X a c * X c b
    have h2 := hpair fun c => P a c * X c b + X a c * P c b
    simp only [h.diagP a, h.diagP b, h.diagX a, h.diagX b, ha', hb', zero_mul, mul_zero, one_mul,
      mul_one, zero_add, add_zero] at h1 h2
    have h3 := h.leP a b
    have h4 := h.leX a b
    show (P a b : ℤ) - X a b = 0
    omega
  · intro a b
    exact h.signed a b

section TwoAction

variable {V : Type*} {G : SimpleGraph V}

def twoAct (σ : SimpleGraph.Aut G) (t : ZMod 2) : SimpleGraph.Aut G := σ ^ t.val

theorem twoAct_add (σ : SimpleGraph.Aut G) (h2 : σ ^ 2 = 1) (s t : ZMod 2) :
    twoAct σ (s + t) = twoAct σ s * twoAct σ t := by
  unfold twoAct
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h2]

theorem twoAct_one (σ : SimpleGraph.Aut G) : twoAct σ 1 = σ := by
  unfold twoAct
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

theorem zmod_two_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

end TwoAction

section InvolutionOrbits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem involution_adj_iff (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2)
    (f : V) (hf : σ f = f) (w : V) : G.Adj w (σ w) ↔ G.Adj f w := by
  obtain ⟨-, hcard, hflip⟩ := involution_fixed_structure hG σ hord
  constructor
  · intro h
    have hsub : G.neighborFinset f ⊆ movedToNeighborFinset σ := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact mem_filter.mpr ⟨mem_univ _, hflip f x hf hx⟩
    have hdeg := hG.degree_eq f
    unfold SimpleGraph.degree at hdeg
    have heq : G.neighborFinset f = movedToNeighborFinset σ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg])
    have hw : w ∈ movedToNeighborFinset σ := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [← heq, SimpleGraph.mem_neighborFinset] at hw
    exact hw
  · exact hflip f w hf

theorem sum_adj_mul_adj (hG : IsConway99 G) (x y : V) :
    ∑ v, (if G.Adj x v then 1 else 0) * (if G.Adj v y then 1 else 0) +
        (if G.Adj x y then 1 else 0) = 2 + if x = y then 12 else 0 := by
  have h := OrbitChart.card_common_add_adj hG x y
  have h2 : G.commonNeighborFinset x y = Finset.univ.filter fun w => G.Adj x w ∧ G.Adj w y := by
    ext w
    simp [G.adj_comm w y]
  rw [h2, Finset.card_filter] at h
  have h3 : ∑ v, (if G.Adj x v then 1 else 0) * (if G.Adj v y then 1 else 0) =
      ∑ v, if G.Adj x v ∧ G.Adj v y then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases ha : G.Adj x v <;> by_cases hb : G.Adj v y <;> simp [ha, hb]
  rw [h3]
  exact h

theorem exists_involutionData (hG : IsConway99 G) (σ : SimpleGraph.Aut G)
    (hord : orderOf σ = 2) :
    ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r := by
  have h2 : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  obtain ⟨hfix, -, -⟩ := involution_fixed_structure hG σ hord
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix
  have hσu : σ u = u := by
    have hmem : u ∈ fixedFinset σ := by
      rw [hu]
      exact Finset.mem_singleton_self u
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨n, C, hact, hrest⟩ := exists_freeChart (twoAct σ) (twoAct_add σ h2)
  have hrestu : C.rest = {u} := by
    ext v
    rw [hrest, Finset.mem_singleton]
    constructor
    · rintro ⟨c, hc, hcv⟩
      rcases zmod_two_cases c with rfl | rfl
      · exact absurd rfl hc
      · rw [twoAct_one] at hcv
        have hmem : v ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
        rw [hu] at hmem
        exact Finset.mem_singleton.mp hmem
    · rintro rfl
      refine ⟨1, by decide, ?_⟩
      rw [twoAct_one]
      exact hσu
  have hcard := C.card_eq
  rw [hG.card_eq, hrestu, Finset.card_singleton, ZMod.card] at hcard
  have hn : n = 49 := by omega
  subst hn
  have e01 : ((0 : ZMod 2) + 1) = 1 := by decide
  have e11 : ((1 : ZMod 2) + 1) = 0 := by decide
  have hshift : ∀ (a : Fin 49) (j : ZMod 2), σ (C.Ψ (a, j)) = C.Ψ (a, j + 1) := by
    intro a j
    have h := C.shift a j 1
    rw [hact, twoAct_one] at h
    exact h
  have hX' : ∀ c b : Fin 49,
      G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 0)) ↔ G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 1)) := by
    intro c b
    have h := C.adj_shift 1 c b 0 1
    rwa [e01, e11] at h
  have hP' : ∀ c b : Fin 49,
      G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 1)) ↔ G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 0)) := by
    intro c b
    have h := C.adj_shift 1 c b 0 0
    rwa [e01] at h
  have hu1 : ∀ b : Fin 49, G.Adj u (C.Ψ (b, 1)) ↔ G.Adj u (C.Ψ (b, 0)) := by
    intro b
    have h := σ.map_rel_iff (a := u) (b := C.Ψ (b, 0))
    rwa [hσu, hshift b 0, e01] at h
  have hsplit : ∀ f : V → ℕ,
      ∑ v, f v = f u + ∑ c : Fin 49, (f (C.Ψ (c, 0)) + f (C.Ψ (c, 1))) := by
    intro f
    rw [C.sum_eq f, hrestu, Finset.sum_singleton, Fintype.sum_prod_type]
    congr 1
  have hne : ∀ a b : Fin 49, C.Ψ (a, 0) ≠ C.Ψ (b, 1) := by
    intro a b h
    have h1 : ((a, 0) : Fin 49 × ZMod 2) = (b, 1) := C.inj h
    have h2' : (0 : ZMod 2) = 1 := congrArg Prod.snd h1
    exact absurd h2' (by decide)
  have heq : ∀ a b : Fin 49, C.Ψ (a, 0) = C.Ψ (b, 0) ↔ a = b := by
    intro a b
    constructor
    · intro h
      have h1 : ((a, 0) : Fin 49 × ZMod 2) = (b, 0) := C.inj h
      exact congrArg Prod.fst h1
    · rintro rfl
      rfl
  have htX : ∀ c b : Fin 49, (if G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 0)) then 1 else 0) =
      (if G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 1)) then (1 : ℕ) else 0) :=
    fun c b => if_congr (hX' c b) rfl rfl
  have htP : ∀ c b : Fin 49, (if G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 1)) then 1 else 0) =
      (if G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 0)) then (1 : ℕ) else 0) :=
    fun c b => if_congr (hP' c b) rfl rfl
  have htu0 : ∀ b : Fin 49, (if G.Adj u (C.Ψ (b, 0)) then 1 else 0) =
      (if G.Adj (C.Ψ (b, 0)) u then (1 : ℕ) else 0) :=
    fun b => if_congr (G.adj_comm u (C.Ψ (b, 0))) rfl rfl
  have htu1 : ∀ b : Fin 49, (if G.Adj u (C.Ψ (b, 1)) then 1 else 0) =
      (if G.Adj (C.Ψ (b, 0)) u then (1 : ℕ) else 0) :=
    fun b => if_congr ((hu1 b).trans (G.adj_comm u (C.Ψ (b, 0)))) rfl rfl
  refine ⟨fun a b => if G.Adj (C.Ψ (a, 0)) (C.Ψ (b, 0)) then 1 else 0,
    fun a b => if G.Adj (C.Ψ (a, 0)) (C.Ψ (b, 1)) then 1 else 0,
    fun a => if G.Adj (C.Ψ (a, 0)) u then 1 else 0, ?_⟩
  refine
    { symmP := fun a b => ?_
      symmX := fun a b => ?_
      leP := fun a b => ?_
      leX := fun a b => ?_
      ler := fun a => ?_
      diagP := fun a => ?_
      diagX := fun a => ?_
      row := fun a => ?_
      sumr := ?_
      quadP := fun a b => ?_
      quadX := fun a b => ?_
      cross := fun b => ?_ }
  · exact if_congr (G.adj_comm _ _) rfl rfl
  · exact if_congr ((G.adj_comm _ _).trans (hX' b a)) rfl rfl
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · have hl := G.loopless (C.Ψ (a, 0))
    simp only [hl, ↓reduceIte]
  · have h := involution_adj_iff hG σ hord u hσu (C.Ψ (a, 0))
    rw [hshift a 0, e01] at h
    exact if_congr (h.trans (G.adj_comm _ _)) rfl rfl
  · have hs : ∑ v, (if G.Adj (C.Ψ (a, 0)) v then 1 else 0) =
        (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) +
          ∑ c : Fin 49, ((if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, 0)) then 1 else 0) +
            (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, 1)) then 1 else 0)) :=
      hsplit fun v => if G.Adj (C.Ψ (a, 0)) v then 1 else 0
    have hdeg := hG.degree_eq (C.Ψ (a, 0))
    unfold SimpleGraph.degree SimpleGraph.neighborFinset at hdeg
    rw [Finset.card_filter, hs] at hdeg
    omega
  · have hs : ∑ v, (if G.Adj u v then 1 else 0) =
        (if G.Adj u u then 1 else 0) +
          ∑ c : Fin 49, ((if G.Adj u (C.Ψ (c, 0)) then 1 else 0) +
            (if G.Adj u (C.Ψ (c, 1)) then 1 else 0)) :=
      hsplit fun v => if G.Adj u v then 1 else 0
    have hdeg := hG.degree_eq u
    unfold SimpleGraph.degree SimpleGraph.neighborFinset at hdeg
    have hl := G.loopless u
    rw [Finset.card_filter, hs] at hdeg
    simp only [hl, ↓reduceIte, htu0, htu1] at hdeg
    have hterm : ∀ c : Fin 49, (if G.Adj (C.Ψ (c, 0)) u then 1 else 0) +
        (if G.Adj (C.Ψ (c, 0)) u then 1 else 0) =
          2 * (if G.Adj (C.Ψ (c, 0)) u then (1 : ℕ) else 0) := fun c => (two_mul _).symm
    simp only [hterm] at hdeg
    rw [← Finset.mul_sum] at hdeg
    omega
  · have hs : ∑ v, (if G.Adj (C.Ψ (a, 0)) v then 1 else 0) *
          (if G.Adj v (C.Ψ (b, 0)) then 1 else 0) =
        (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) * (if G.Adj u (C.Ψ (b, 0)) then 1 else 0) +
          ∑ c : Fin 49,
            ((if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, 0)) then 1 else 0) *
                (if G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 0)) then 1 else 0) +
              (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, 1)) then 1 else 0) *
                (if G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 0)) then 1 else 0)) :=
      hsplit fun v => (if G.Adj (C.Ψ (a, 0)) v then 1 else 0) *
        (if G.Adj v (C.Ψ (b, 0)) then 1 else 0)
    have h := sum_adj_mul_adj hG (C.Ψ (a, 0)) (C.Ψ (b, 0))
    rw [hs, if_congr (heq a b) rfl rfl] at h
    simp only [htX, htu0] at h
    omega
  · have hs : ∑ v, (if G.Adj (C.Ψ (a, 0)) v then 1 else 0) *
          (if G.Adj v (C.Ψ (b, 1)) then 1 else 0) =
        (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) * (if G.Adj u (C.Ψ (b, 1)) then 1 else 0) +
          ∑ c : Fin 49,
            ((if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, 0)) then 1 else 0) *
                (if G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 1)) then 1 else 0) +
              (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, 1)) then 1 else 0) *
                (if G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 1)) then 1 else 0)) :=
      hsplit fun v => (if G.Adj (C.Ψ (a, 0)) v then 1 else 0) *
        (if G.Adj v (C.Ψ (b, 1)) then 1 else 0)
    have h := sum_adj_mul_adj hG (C.Ψ (a, 0)) (C.Ψ (b, 1))
    have hnab := hne a b
    rw [hs] at h
    simp only [hnab, ↓reduceIte, htP, htu1] at h
    omega
  · have hs : ∑ v, (if G.Adj u v then 1 else 0) * (if G.Adj v (C.Ψ (b, 0)) then 1 else 0) =
        (if G.Adj u u then 1 else 0) * (if G.Adj u (C.Ψ (b, 0)) then 1 else 0) +
          ∑ c : Fin 49,
            ((if G.Adj u (C.Ψ (c, 0)) then 1 else 0) *
                (if G.Adj (C.Ψ (c, 0)) (C.Ψ (b, 0)) then 1 else 0) +
              (if G.Adj u (C.Ψ (c, 1)) then 1 else 0) *
                (if G.Adj (C.Ψ (c, 1)) (C.Ψ (b, 0)) then 1 else 0)) :=
      hsplit fun v => (if G.Adj u v then 1 else 0) * (if G.Adj v (C.Ψ (b, 0)) then 1 else 0)
    have h := sum_adj_mul_adj hG u (C.Ψ (b, 0))
    have hl := G.loopless u
    have hmem : u ∈ C.rest := by
      rw [hrestu]
      exact Finset.mem_singleton_self u
    have hub : u ≠ C.Ψ (b, 0) := fun e => (C.mem_rest u).mp hmem (b, 0) e.symm
    rw [hs] at h
    simp only [hl, hub, ↓reduceIte, zero_mul, zero_add, htu0, htu1, htX] at h
    omega

theorem exists_signedData (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S := by
  obtain ⟨P, X, r, h⟩ := exists_involutionData hG σ hord
  exact ⟨_, h.signedData⟩

end InvolutionOrbits

section OrbitGraph

abbrev OV := Option (Fin 49 × Bool)

def orbitInd (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ) : OV → OV → ℕ
  | none, none => 0
  | none, some (a, _) => r a
  | some (a, _), none => r a
  | some (a, i), some (b, j) => if i = j then P a b else X a b

variable {P X : Fin 49 → Fin 49 → ℕ} {r : Fin 49 → ℕ}

theorem orbitInd_symm (h : InvolutionData P X r) (x y : OV) :
    orbitInd P X r x y = orbitInd P X r y x := by
  rcases x with _ | ⟨a, i⟩ <;> rcases y with _ | ⟨b, j⟩
  · rfl
  · rfl
  · rfl
  · show (if i = j then P a b else X a b) = if j = i then P b a else X b a
    rw [h.symmP a b, h.symmX a b]
    by_cases hij : i = j
    · have hji : j = i := hij.symm
      simp only [hij, ↓reduceIte]
    · have hji : ¬ j = i := fun e => hij e.symm
      simp only [hij, hji, ↓reduceIte]

theorem orbitInd_self (h : InvolutionData P X r) (x : OV) : orbitInd P X r x x = 0 := by
  rcases x with _ | ⟨a, i⟩
  · rfl
  · show (if i = i then P a a else X a a) = 0
    simp only [↓reduceIte]
    exact h.diagP a

theorem orbitInd_le (h : InvolutionData P X r) (x y : OV) : orbitInd P X r x y ≤ 1 := by
  rcases x with _ | ⟨a, i⟩ <;> rcases y with _ | ⟨b, j⟩
  · exact Nat.zero_le 1
  · exact h.ler b
  · exact h.ler a
  · show (if i = j then P a b else X a b) ≤ 1
    have h1 := h.leP a b
    have h2 := h.leX a b
    split_ifs <;> assumption

theorem sum_ov (f : OV → ℕ) :
    ∑ x, f x = f none + ∑ c : Fin 49, (f (some (c, false)) + f (some (c, true))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have e : ∀ c : Fin 49,
      ∑ y : Bool, f (some (c, y)) = f (some (c, false)) + f (some (c, true)) := by
    intro c
    rw [Fintype.sum_bool, add_comm]
  rw [Finset.sum_congr rfl fun c _ => e c]

theorem orbitInd_sum (h : InvolutionData P X r) (x y : OV) :
    ∑ v, orbitInd P X r x v * orbitInd P X r v y + orbitInd P X r x y =
      2 + if x = y then 12 else 0 := by
  have hsq : ∀ c, r c * r c = r c := by
    intro c
    have h1 := h.ler c
    obtain h0 | h0 : r c = 0 ∨ r c = 1 := by omega
    · rw [h0]
    · rw [h0]
  rw [sum_ov]
  rcases x with _ | ⟨a, i⟩ <;> rcases y with _ | ⟨b, j⟩
  · simp only [orbitInd, hsq, ↓reduceIte, mul_zero, zero_add, add_zero]
    rw [Finset.sum_add_distrib, h.sumr]
  · have hc := h.cross b
    cases j
    · simp only [orbitInd, ↓reduceIte, Bool.true_eq_false, zero_mul, zero_add, reduceCtorEq]
      omega
    · simp only [orbitInd, ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, reduceCtorEq]
      rw [Finset.sum_congr rfl fun c _ => add_comm (r c * X c b) (r c * P c b)]
      omega
  · have hc := h.cross a
    have e1 : ∀ c, P a c * r c + X a c * r c = r c * P c a + r c * X c a := by
      intro c
      rw [h.symmP a c, h.symmX a c, mul_comm (P c a), mul_comm (X c a)]
    have e2 : ∀ c, X a c * r c + P a c * r c = r c * P c a + r c * X c a := by
      intro c
      rw [h.symmP a c, h.symmX a c, mul_comm (P c a), mul_comm (X c a), add_comm]
    cases i
    · simp only [orbitInd, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, reduceCtorEq]
      rw [Finset.sum_congr rfl fun c _ => e1 c]
      omega
    · simp only [orbitInd, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add, reduceCtorEq]
      rw [Finset.sum_congr rfl fun c _ => e2 c]
      omega
  · have hP := h.quadP a b
    have hX := h.quadX a b
    cases i <;> cases j
    · simp only [orbitInd, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Option.some.injEq,
        Prod.mk.injEq, and_true]
      omega
    · simp only [orbitInd, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
        Prod.mk.injEq, and_false]
      omega
    · simp only [orbitInd, ↓reduceIte, Bool.true_eq_false, Option.some.injEq,
        Prod.mk.injEq, and_false]
      rw [Finset.sum_congr rfl fun c _ => add_comm (X a c * P c b) (P a c * X c b)]
      omega
    · simp only [orbitInd, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Option.some.injEq,
        Prod.mk.injEq, and_true]
      rw [Finset.sum_congr rfl fun c _ => add_comm (X a c * X c b) (P a c * P c b)]
      omega

def orbitGraph (h : InvolutionData P X r) : SimpleGraph OV where
  Adj x y := orbitInd P X r x y = 1
  symm := by
    intro x y hxy
    rw [orbitInd_symm h y x]
    exact hxy
  loopless := by
    intro x hx
    rw [orbitInd_self h x] at hx
    exact absurd hx (by decide)

instance orbitGraphDecidableRel (h : InvolutionData P X r) : DecidableRel (orbitGraph h).Adj :=
  fun x y => inferInstanceAs (Decidable (orbitInd P X r x y = 1))

theorem orbitGraph_isConway99 (h : InvolutionData P X r) : IsConway99 (orbitGraph h) := by
  have hle := orbitInd_le h
  have hcommon : ∀ x y, ((orbitGraph h).commonNeighborFinset x y).card =
      ∑ v, orbitInd P X r x v * orbitInd P X r v y := by
    intro x y
    have e : (orbitGraph h).commonNeighborFinset x y =
        Finset.univ.filter fun v => orbitInd P X r x v = 1 ∧ orbitInd P X r v y = 1 := by
      ext v
      rw [SimpleGraph.mem_commonNeighborFinset, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      show orbitInd P X r x v = 1 ∧ orbitInd P X r y v = 1 ↔ _
      rw [orbitInd_symm h y v]
    rw [e, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 := hle x v
    have h2 := hle v y
    obtain h3 | h3 : orbitInd P X r x v = 0 ∨ orbitInd P X r x v = 1 := by omega
    · simp [h3]
    · obtain h4 | h4 : orbitInd P X r v y = 0 ∨ orbitInd P X r v y = 1 := by omega
      · simp [h4]
      · simp [h3, h4]
  unfold IsConway99 IsStronglyRegular
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · intro x
    have e : (orbitGraph h).degree x = ((orbitGraph h).commonNeighborFinset x x).card := by
      unfold SimpleGraph.degree SimpleGraph.commonNeighborFinset
      rw [Finset.inter_self]
    rw [e, hcommon]
    have h1 := orbitInd_sum h x x
    rw [orbitInd_self h x] at h1
    simp only [↓reduceIte] at h1
    omega
  · intro x y hxy
    rw [hcommon]
    have h1 := orbitInd_sum h x y
    have hne : x ≠ y := (orbitGraph h).ne_of_adj hxy
    have h2 : orbitInd P X r x y = 1 := hxy
    simp only [hne, ↓reduceIte] at h1
    omega
  · intro x y hne hxy
    rw [hcommon]
    have h1 := orbitInd_sum h x y
    have h3 : ¬ orbitInd P X r x y = 1 := hxy
    have h4 := hle x y
    simp only [hne, ↓reduceIte] at h1
    omega

def swapMap : OV → OV
  | none => none
  | some (a, i) => some (a, !i)

theorem swapMap_swapMap (x : OV) : swapMap (swapMap x) = x := by
  rcases x with _ | ⟨a, i⟩
  · rfl
  · show some (a, !(!i)) = some (a, i)
    rw [Bool.not_not]

def swapEquiv : OV ≃ OV where
  toFun := swapMap
  invFun := swapMap
  left_inv := swapMap_swapMap
  right_inv := swapMap_swapMap

theorem orbitInd_swapMap (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ) (x y : OV) :
    orbitInd P X r (swapMap x) (swapMap y) = orbitInd P X r x y := by
  rcases x with _ | ⟨a, i⟩ <;> rcases y with _ | ⟨b, j⟩
  · rfl
  · rfl
  · rfl
  · show (if (!i) = (!j) then P a b else X a b) = if i = j then P a b else X a b
    cases i <;> cases j <;> rfl

theorem exists_involution_of_involutionData (h : InvolutionData P X r) :
    ∃ (K : SimpleGraph OV) (_ : DecidableRel K.Adj), IsConway99 K ∧
      ∃ τ : SimpleGraph.Aut K, orderOf τ = 2 := by
  let τ : SimpleGraph.Aut (orbitGraph h) :=
    { toEquiv := swapEquiv
      map_rel_iff' := fun {a b} => by
        show orbitInd P X r (swapMap a) (swapMap b) = 1 ↔ orbitInd P X r a b = 1
        rw [orbitInd_swapMap] }
  refine ⟨orbitGraph h, inferInstance, orbitGraph_isConway99 h, τ, ?_⟩
  have hτ : ∀ x : OV, τ x = swapMap x := fun _ => rfl
  apply orderOf_eq_prime
  · refine SimpleGraph.Iso.ext fun x => ?_
    rw [pow_two, SimpleGraph.Aut.mul_apply, hτ, hτ, swapMap_swapMap, SimpleGraph.Aut.one_apply]
  · intro h1
    have h2 : τ (some ((0 : Fin 49), false)) = some ((0 : Fin 49), false) := by
      rw [h1]
      rfl
    rw [hτ] at h2
    exact absurd h2 (by decide)

end OrbitGraph

end Conway99
