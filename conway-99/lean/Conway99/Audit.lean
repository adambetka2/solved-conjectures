import Conway99

namespace Conway99.Audit

open Finset Matrix

example {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : SimpleGraph.Iso G H) (hG : IsConway99 G) : IsConway99 H :=
  hG.iso_congr e

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Conway99Problem :=
  conway99Problem_of_isConway99 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v) :
    k * (k - lam - 1) = mu * (v - k - 1) :=
  srg_param_eq hG hv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) :
    let A := G.adjMatrix ℝ
    A * A + ((mu : ℝ) - (lam : ℝ)) • A + ((mu : ℝ) - (k : ℝ)) • (1 : Matrix V V ℝ) =
      (mu : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) :=
  srg_adj_sq hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    let A := G.adjMatrix ℝ
    (A - (3 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ ((A + (4 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ x) = 0 :=
  conway99_minpoly_on_orth hG hx

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    let hA := adjMatrix_isHermitian G
    let mult := fun val : ℝ => (Finset.univ.filter (fun i : V => hA.eigenvalues i = val)).card
    (∀ i : V, hA.eigenvalues i = 14 ∨ hA.eigenvalues i = 3 ∨ hA.eigenvalues i = -4) ∧
    mult 14 = 1 ∧ mult 3 = 54 ∧ mult (-4) = 44 ∧
    (1 + 54 + 44 = 99) ∧
    ((14 : ℤ) + 54 * 3 + 44 * (-4) = 0) ∧
    ((14 : ℤ) ^ 2 + 54 * 3 ^ 2 + 44 * (-4) ^ 2 = 99 * 14) :=
  conway99_spectrum hG

example : SatisfiesKreinBounds 14 3 (-4) ∧ SatisfiesAbsoluteBounds 99 54 44 :=
  conway99_krein_and_absolute_bounds

example {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 99) :
    ∀ a b : G, a * b = b * a :=
  order_99_is_abelian hcard

example {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hcard : Fintype.card G = 99)
    (S : Finset G) (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ¬ IsConway99 (cayleyGraph S) :=
  no_cayley_conway99 hcard S h1 hsym

example {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {lam mu : ℕ} (hmu : 2 ≤ mu)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = lam)
    (hmu_eq : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = mu) :
    ∀ u v : W, H.degree u = H.degree v :=
  regular_of_commonNeighbors_const_ge_two H hmu hlam hmu_eq

example {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hle : Fintype.card W ≤ 99)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = 1)
    (hmu : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = 2) :
    Fintype.card W ∈ ({0, 1, 3, 9, 99} : Finset ℕ) :=
  card_of_lam1_mu2_le_99 H hle hlam hmu

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hp13 : 13 ≤ p) :
    ¬ (p ∣ Nat.card (SimpleGraph.Aut G)) :=
  no_prime_dvd_aut_card_ge_13 hG hp hp13

example : ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj), IsStronglyRegular G 9 4 1 2 :=
  exists_srg_9_4_1_2

example : Conway99Problem ↔
    ∃ (H : _root_.SimpleGraph (Fin 99)) (_ : DecidableRel H.Adj), H.IsSRGWith 99 14 1 2 :=
  conway99Problem_iff_exists_isSRGWith

example : Conway99Problem ↔
    ∃ H : _root_.SimpleGraph (Fin 99), H.LocallyLinear ∧ NonEdgesAreDiagonals H :=
  conway99Problem_iff_locallyLinear

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k : ℕ} (hG : IsStronglyRegular G v k 1 2) (hv : 0 < v) :
    (v, k) ∈ ({(1, 0), (3, 2), (9, 4), (99, 14), (243, 22), (6273, 112), (494019, 994)} :
      Finset (ℕ × ℕ)) :=
  card_degree_mem_of_srg_lam1_mu2 hG hv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : ∀ x, σ (σ x) = x) :
    14 ∣ (movedToNeighborFinset σ).card + 4 * (fixedFinset σ).card + 360 :=
  involution_trace_congruence hG σ hσ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    (fixedFinset σ).card = 1 ∧ (movedToNeighborFinset σ).card = 14 ∧
      ∀ f a : V, σ f = f → G.Adj f a → G.Adj a (σ a) :=
  involution_fixed_structure hG σ hord

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} (hp : Nat.Prime p) (σ : SimpleGraph.Aut G) (hord : orderOf σ = p) {f : V}
    (hf : σ f = f) :
    (G.neighborFinset f).card ≡ (fixedNeighbors σ f).card [MOD p] :=
  card_fixedNeighbors_modEq hp σ hord hf

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3) :
    (fixedFinset σ).card ∈ ({0, 3} : Finset ℕ) :=
  fixed_card_of_order_three hG σ hord

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) {u w : V}
    (hu : σ u = u) (hwu : w ≠ u) (hnw : ¬ G.Adj u w) :
    σ w ≠ w ∧ ¬ G.Adj w (σ w) ∧
      ∀ c ∈ G.commonNeighborFinset w (σ w),
        σ c ∈ G.commonNeighborFinset w (σ w) ∧ σ c ≠ c ∧ c ≠ u ∧ ¬ G.Adj u c :=
  involution_antipodal_quadrangles hG σ hord hu hwu hnw

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {u w : V} (hw : w ∈ nonNeighborFinset G u) :
    IsNonadjacentNeighborPair G u (G.commonNeighborFinset u w) :=
  commonNeighbors_isNonadjacentNeighborPair hG hw

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (u : V) {w w' : V} (hw : w ∈ nonNeighborFinset G u)
    (hw' : w' ∈ nonNeighborFinset G u)
    (heq : G.commonNeighborFinset u w = G.commonNeighborFinset u w') : w = w' :=
  commonNeighbors_injOn_nonNeighbors hG u hw hw' heq

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {u : V} {s : Finset V} (hs : IsNonadjacentNeighborPair G u s) :
    ∃ w ∈ nonNeighborFinset G u, G.commonNeighborFinset u w = s :=
  exists_nonNeighbor_of_nonadjacentNeighborPair hG hs

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {g : Fin 3 × Fin 3 → V} (hg : IsInducedGrid G g) {x : V}
    (hx : ∀ p, g p ≠ x) :
    ((Finset.univ.image g).filter (G.Adj x)).card = 1 :=
  grid_outside_neighbor_card hG hg hx

example (H : Pr → Pr → Prop) [DecidableRel H] (hsymm : ∀ w z, H w z → H z w)
    (hirr : ∀ w, ¬ H w w) :
    IsStronglyRegular (hangingGraph H hsymm hirr) 99 14 1 2 ↔ HangingConds H :=
  hangingGraph_isStronglyRegular_iff H hsymm hirr

example : Conway99Problem ↔
    ∃ (H : Pr → Pr → Prop) (_ : DecidableRel H),
      (∀ w z, H w z → H z w) ∧ (∀ w, ¬ H w w) ∧ HangingConds H :=
  conway99Problem_iff_hangingConds

example : Conway99Problem ↔ ∃ H : Pr → Pr → Bool, HangingSolution H :=
  conway99Problem_iff_exists_hangingSolution

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) {n : ℕ} (hn : 0 < n) (hσ : σ ^ n = 1) :
    ∃ m : ℕ, ∑ j ∈ Finset.range n,
        ((movedToNeighborFinset (σ ^ j)).card + 4 * (fixedFinset (σ ^ j)).card) =
      7 * n * m + 18 * n :=
  cyclic_trace_identity hG σ hn hσ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 5 :=
  orderOf_ne_five hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ Nat.card (SimpleGraph.Aut G)) :
    p ∈ ({2, 3, 7, 11} : Finset ℕ) :=
  prime_dvd_card_aut_mem hG hp hdvd

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) : orderOf ρ ≠ 4 :=
  orderOf_ne_four hG ρ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 2) (hτ : orderOf τ = 2)
    (hcomm : σ * τ = τ * σ) : σ = τ :=
  eq_of_commuting_involutions hG σ τ hσ hτ hcomm

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ¬ 4 ∣ Nat.card (SimpleGraph.Aut G) ∧ ¬ 49 ∣ Nat.card (SimpleGraph.Aut G) ∧
      ¬ 121 ∣ Nat.card (SimpleGraph.Aut G) :=
  ⟨not_four_dvd_card_aut hG, not_49_dvd_card_aut hG, not_121_dvd_card_aut hG⟩

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (K : Subgroup (SimpleGraph.Aut G)) (hK : Nat.card K = 9) (v : V) :
    ∃ g ∈ K, g v ≠ v :=
  exists_moved_of_card_nine hG K hK v

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : ¬ 81 ∣ Nat.card (SimpleGraph.Aut G) :=
  not_81_dvd_card_aut hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 4158 :=
  card_aut_dvd hG

example (R : Fin 9 → Fin 9 → ℕ) :
    ¬ ((∀ i j, R i j = R j i) ∧
      (∀ i, R i i = if i = 0 ∨ 5 ≤ (i : ℕ) then 2 else 0) ∧
      (∀ i, ∑ j, R i j = 14) ∧
      (∀ i j, ∑ k, R i k * R j k + R i j = if i = j then 34 else 22)) :=
  not_isOrbitMatrix R

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ} [NeZero p]
    (σ : SimpleGraph.Aut G) (hσ : σ ^ p = 1)
    (hfree : ∀ j : ℕ, 0 < j → j < p → ∀ v, (σ ^ j) v ≠ v) :
    ∃ (n : ℕ) (Ψ : Fin n × ZMod p ≃ V),
      ∀ (a : Fin n) (j c : ZMod p), (σ ^ c.val) (Ψ (a, j)) = Ψ (a, j + c) :=
  exists_shift_equiv σ hσ hfree

example {H : SimpleGraph (Fin 9 × ZMod 11)} [DecidableRel H.Adj] (hH : IsConway99 H)
    (hinv : ∀ (c : ZMod 11) (a b : Fin 9) (i j : ZMod 11),
      H.Adj (a, i + c) (b, j + c) ↔ H.Adj (a, i) (b, j)) : False :=
  no_shiftInvariant_conway99 hH hinv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 11 :=
  orderOf_ne_eleven hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ Nat.card (SimpleGraph.Aut G)) :
    p ∈ ({2, 3, 7} : Finset ℕ) :=
  prime_dvd_card_aut_mem_three hG hp hdvd

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 378 :=
  card_aut_dvd_378 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) (hg : g ≠ 1) : (fixedFinset g).card ≤ 3 :=
  card_fixedFinset_le_three hG g hg

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) (u : V) (hu : g u = u)
    (hN : ∀ a, G.Adj u a → g a = a) : g = 1 :=
  eq_one_of_fixes_neighbors hG g u hu hN

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 2) (hτ : orderOf τ = 2)
    (u : V) (huσ : σ u = u) (huτ : τ u = u) : σ = τ :=
  eq_of_involutions_fixing hG σ τ hσ hτ u huσ huτ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ κ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (hκ : orderOf κ = 3) :
    σ * κ ≠ κ * σ :=
  fun h => not_commute_of_order_seven_three hG σ κ hσ hκ h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) : orderOf ρ ≠ 21 :=
  orderOf_ne_twentyone hG ρ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (hτ : orderOf τ = 2) :
    τ * σ * τ ≠ σ⁻¹ :=
  fun h => not_inverts_of_order_seven hG σ τ hσ hτ h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (v : V) :
    Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) ∣ 42 :=
  card_stabilizer_dvd hG v

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (h7 : 7 ∣ Nat.card (SimpleGraph.Aut G)) :
    ¬ 9 ∣ Nat.card (SimpleGraph.Aut G) :=
  not_nine_dvd_of_seven_dvd hG h7

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (u : V)
    (hu : σ u = u) : τ u = u :=
  fixes_of_order_seven hG σ τ hσ u hu

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (hτ : orderOf τ = 2) :
    σ * τ = τ * σ :=
  commute_of_order_seven_two hG σ τ hσ hτ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∣ 54 ∨ Nat.card (SimpleGraph.Aut G) ∣ 42 :=
  card_aut_dvd_54_or_42 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) : orderOf ρ ≠ 14 :=
  orderOf_ne_fourteen hG ρ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : ¬ 14 ∣ Nat.card (SimpleGraph.Aut G) :=
  not_fourteen_dvd_card_aut hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∣ 54 ∨ Nat.card (SimpleGraph.Aut G) ∣ 21 :=
  card_aut_dvd_54_or_21 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) :
    ∃ (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ),
      (∀ s t, R s t = R t s) ∧
      (∀ s, c s = 1 ∨ c s = -1 ∨ c s = 0) ∧
      (∑ s, c s = 0) ∧ (∑ s, c s * c s = 6) ∧
      (∀ s, ∑ t, R s t = 12) ∧
      (∀ s, ∑ t, c t * (R s t : ℤ) = 0) ∧
      (∀ s t, ∑ k, (R s k : ℤ) * (R t k : ℤ) + (R s t : ℤ) + 2 * c s * c t =
        if s = t then 24 else 12) ∧
      (∀ s, R s s = 0 ∨ R s s = 2) ∧
      (∑ s, R s s = 0 ∨ ∑ s, R s s = 14) :=
  seven_orbit_matrix hG σ hσ

example (S : GramSearch.Spec) (h : GramSearch.dfs S S.n 0 GramSearch.init = false)
    (G : ℕ → ℕ → ℤ) : ¬ GramSearch.Model S G :=
  GramSearch.not_model S h G

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 7 :=
  orderOf_ne_seven hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : ¬ 7 ∣ Nat.card (SimpleGraph.Aut G) :=
  not_seven_dvd_card_aut hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 54 :=
  card_aut_dvd_54 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 9) :
    ∃ R : Fin 11 → Fin 11 → ℕ,
      (∀ s t, R s t = R t s) ∧
      (∀ s, ∑ t, R s t = 14) ∧
      (∀ s t, ∑ k, R s k * R t k + R s t = if s = t then 30 else 18) ∧
      (∀ s, R s s = 0 ∨ R s s = 2) ∧
      ∑ s, R s s = 16 :=
  nine_orbit_matrix hG σ hσ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 9 :=
  orderOf_ne_nine hG σ

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 54 :=
  card_graphAut_dvd_54 H h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ∈ ({1, 2, 3, 6} : Finset ℕ) :=
  orderOf_mem hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (v : V) :
    Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) ∣ 6 :=
  card_stabilizer_dvd_six hG v

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ∈ ({1, 2, 3, 6} : Finset ℕ) :=
  orderOf_graphAut_mem H h σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : σ ^ 6 = 1 :=
  pow_six_eq_one hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (hcomm : Commute α β) :
    ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ (i ≠ 0 ∨ j ≠ 0) ∧ ∃ v, (α ^ i * β ^ j) v = v :=
  exists_fixed_of_commute hG α β hα hβ hcomm

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (H : Subgroup (SimpleGraph.Aut G)) (hH : Nat.card H = 9) :
    ∃ h ∈ H, h ≠ 1 ∧ ∃ v, h v = v :=
  exists_fixed_of_card_nine hG H hH

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (H : Subgroup (SimpleGraph.Aut G)) (hH : Nat.card H = 9) :
    Nat.card {h : H // fixedFinset (h : SimpleGraph.Aut G) = ∅} = 2 :=
  card_free_of_card_nine hG H hH

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : ¬ 27 ∣ Nat.card (SimpleGraph.Aut G) :=
  not_27_dvd_card_aut hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 18 :=
  card_aut_dvd_18 hG

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 18 :=
  card_graphAut_dvd_18 H h

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (K : Subgroup (H ≃g H)) (hK : Nat.card K = 9) :
    ∃ g ∈ K, g ≠ 1 ∧ ∃ v, g v = v :=
  exists_fixed_graphAut_of_card_nine H h K hK

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (H : Subgroup (SimpleGraph.Aut G)) (hH : Nat.card H = 9) : False :=
  subgroup_nine_false hG H hH

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : ¬ 9 ∣ Nat.card (SimpleGraph.Aut G) :=
  not_nine_dvd_card_aut hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 6 :=
  card_aut_dvd_six hG

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 6 :=
  card_graphAut_dvd_six H h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) (h6 : orderOf ρ = 6) :
    ∃ u x y : V, u ≠ x ∧ u ≠ y ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y ∧
      ρ u = u ∧ ρ x = y ∧ ρ y = x ∧
      fixedFinset (ρ ^ 3) = {u} ∧ fixedFinset (ρ ^ 2) = {u, x, y} ∧
      ∀ v : V, v ≠ u → v ≠ x → v ≠ y → ∀ k : ℕ, 0 < k → k < 6 → (ρ ^ k) v ≠ v :=
  order_six_structure hG ρ h6

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (v : V) (T : Finset V)
    (hT : ∀ w ∈ T, ∃ σ : SimpleGraph.Aut G, σ v = w) : T.card ≤ 6 :=
  card_le_six_of_subset_orbit hG v T hT

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (S : Finset V)
    (hS : ∀ w : V, ∃ v ∈ S, ∃ σ : SimpleGraph.Aut G, σ v = w) : 17 ≤ S.card :=
  seventeen_le_card_of_meets_orbits hG S hS

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (v : V) : ∃ w : V, ∀ σ : SimpleGraph.Aut G, σ v ≠ w :=
  exists_not_mapped hG v

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (v : V) (T : Finset V)
    (hT : ∀ w ∈ T, ∃ g : H ≃g H, g v = w) : T.card ≤ 6 :=
  graphAut_card_le_six_of_subset_orbit H h v T hT

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (S : Finset V)
    (hS : ∀ w : V, ∃ v ∈ S, ∃ g : H ≃g H, g v = w) : 17 ≤ S.card :=
  graphAut_seventeen_le_card_of_meets_orbits H h S hS

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (v : V) : ∃ w : V, ∀ g : H ≃g H, g v ≠ w :=
  graphAut_exists_not_mapped H h v

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) (h6 : orderOf ρ = 6) :
    ∃ (R : Fin 16 → Fin 16 → ℕ) (B C : Fin 16 → ℕ), SixData R B C :=
  exists_sixData hG ρ h6

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 6 :=
  orderOf_ne_six hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ∈ ({1, 2, 3} : Finset ℕ) :=
  orderOf_mem_three hG σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a b : SimpleGraph.Aut G) (ha : orderOf a = 2) (hb : orderOf b = 3) :
    ¬ Commute a b :=
  not_commute_of_order_two_three hG a b ha hb

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (h6 : Nat.card (SimpleGraph.Aut G) = 6) :
    ¬ IsCyclic (SimpleGraph.Aut G) :=
  not_isCyclic_of_card_six hG h6

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3)
    (hinv : a * c * a⁻¹ = c⁻¹) : fixedFinset c = ∅ :=
  fixedFinset_eq_empty_of_inverted hG a c ha hc hinv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    a * c * a⁻¹ = c⁻¹ :=
  conj_eq_inv_of_order_two_three hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    fixedFinset c = ∅ :=
  fixedFinset_eq_empty_of_order_two_three hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (c : SimpleGraph.Aut G) (hc : orderOf c = 3) (v : V) (hv : c v = v) :
    Nat.card (SimpleGraph.Aut G) = 3 :=
  card_aut_eq_three_of_fixed hG c hc v hv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (hcomm : ∀ a b : SimpleGraph.Aut G, a * b = b * a) :
    Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three_of_commutative hG hcomm

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) (f : V) (hf : σ f = f)
    (w : V) : G.Adj w (σ w) ↔ G.Adj f w :=
  involution_adj_iff hG σ hord f hf w

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (N : Fin 33 → Fin 33 → ℕ) (π : Fin 33 → Fin 33) (p : Fin 33), DihedralData N π p :=
  exists_dihedralData hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E :=
  exists_pairData hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), ¬ PairData P M T E) :
    Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three_of_pairData_false hG hno

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) (h3 : g ^ 3 = 1) :
    3 ∣ (G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ).card :=
  three_dvd_card_fixedTriangles hG g h3

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) (h3 : g ^ 3 = 1) (hfree : fixedFinset g = ∅) :
    (G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ).card = 6 ∨
      (G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ).card = 27 :=
  card_fixedTriangles_of_free hG g h3 hfree

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) (h3 : g ^ 3 = 1)
    (hcard : (fixedFinset g).card = 3) :
    (G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ).card = 3 ∨
      (G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ).card = 24 :=
  card_fixedTriangles_of_fixed hG g h3 hcard

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) (hord : orderOf g = 3) :
    (G.triangleFinset.filter fun Δ => Δ.image (fun v => g v) = Δ).card ∈
      ({3, 6, 24, 27} : Finset ℕ) :=
  card_fixedTriangles_of_orderOf_three hG g hord

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3)
    (u : V) (hu : a u = u) : ¬ G.Adj u (c u) :=
  not_adj_fixed_of_order_two_three hG a c ha hc u hu

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a₁ a₂ : SimpleGraph.Aut G) (h₁ : orderOf a₁ = 2) (h₂ : orderOf a₂ = 2)
    (hne : a₁ ≠ a₂) (u₁ u₂ : V) (hu₁ : a₁ u₁ = u₁) (hu₂ : a₂ u₂ = u₂) : ¬ G.Adj u₁ u₂ :=
  not_adj_fixed_of_involutions hG a₁ a₂ h₁ h₂ hne u₁ u₂ hu₁ hu₂

example {P M : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ} (h : PairData P M T 1)
    (hk : 1 + ∑ a, P a a = 6 ∨ 1 + ∑ a, P a a = 27) : False :=
  h.one_false hk

example {P M : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ} {E : ℕ} (h : PairData P M T E) :
    SumData (fun a b => P a b + M a b) T E :=
  h.sumData

example {R : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ} (h : SumData R T 0) :
    ∃ z, T z = 2 ∧ R z z = 2 ∧ (∀ c, c ≠ z → T c ≤ 1) ∧ (∀ c, T c = 1 → R z c = 0) ∧
      ∀ c, T c = 0 → R z c = 1 :=
  h.zero_row

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (R : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), SumData R T 0 :=
  exists_sumData_zero hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G)
    (hno : ∀ (R : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), ¬ SumData R T 0) :
    Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three_of_sumData_zero_false hG hno

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), PairData P M T 0 ∧ ∑ a, P a a = 6 :=
  exists_pairData_zero hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ),
      PairData P M T 0 → ∑ a, P a a ≠ 6) :
    Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three_of_pairData_zero_false hG hno

example {R : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ} (h : SumData R T 0) : False :=
  h.zero_false

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (a c : SimpleGraph.Aut G) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    False :=
  orderOf_two_three_false hG a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∈ ({1, 2, 3} : Finset ℕ) :=
  card_aut_mem_three hG

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ≤ 3 :=
  card_graphAut_le_three H h

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∈ ({1, 2, 3} : Finset ℕ) :=
  card_graphAut_mem_three H h

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ≠ 6 :=
  orderOf_graphAut_ne_six H h σ

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ∈ ({1, 2, 3} : Finset ℕ) :=
  orderOf_graphAut_mem_three H h σ

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (a b : H ≃g H) (ha : orderOf a = 2) (hb : orderOf b = 3) :
    ¬ Commute a b :=
  not_commute_graphAut_of_order_two_three H h a b ha hb

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (h6 : Nat.card (H ≃g H) = 6) : ¬ IsCyclic (H ≃g H) :=
  not_isCyclic_graphAut_of_card_six H h h6

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (hcomm : ∀ a b : H ≃g H, a * b = b * a) :
    Nat.card (H ≃g H) ≤ 3 :=
  card_graphAut_le_three_of_commutative H h hcomm

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (a c : H ≃g H) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E :=
  exists_pairData_of_graphAut H h a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), ¬ PairData P M T E) :
    Nat.card (H ≃g H) ≤ 3 :=
  card_graphAut_le_three_of_pairData_false H h hno

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (a c : H ≃g H) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), PairData P M T 0 ∧ ∑ a, P a a = 6 :=
  exists_pairData_zero_of_graphAut H h a c ha hc

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ),
      PairData P M T 0 → ∑ a, P a a ≠ 6) :
    Nat.card (H ≃g H) ≤ 3 :=
  card_graphAut_le_three_of_pairData_zero_false H h hno

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : SimpleGraph.Aut G) : orderOf g ≠ 3 :=
  orderOf_ne_three hG g

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 2 :=
  card_aut_dvd_two hG

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 2 :=
  card_graphAut_dvd_two H h

example {V : Type*} [Fintype V] [DecidableEq V] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ≠ 3 :=
  orderOf_graphAut_ne_three H h σ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ((G.triangleFinset.powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
        Disjoint L M ∧ ((L ×ˢ M).filter fun e => G.Adj e.1 e.2).card = 2).card +
      3 * ((G.triangleFinset.powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
        Disjoint L M ∧ ((L ×ˢ M).filter fun e => G.Adj e.1 e.2).card = 3).card = 4158 :=
  trianglePairs_identity hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : 858 ≤ (trianglePairs G 2).card :=
  trianglePairs_two_ge hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : (trianglePairs G 3).card ≤ 1100 :=
  trianglePairs_three_le hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (u : V) (i : Fin 5) :
    Module.finrank ℚ (Module.End.eigenspace
      (Matrix.of fun s t : {v // v ≠ u ∧ ¬ G.Adj u v} =>
        if G.Adj s.1 t.1 then (1 : ℚ) else 0).mulVecLin
      ((![12, 3, 0, -2, -4] : Fin 5 → ℚ) i)) = (![1, 40, 7, 6, 30] : Fin 5 → ℕ) i :=
  finrank_nonNeighbor_eigenspace hG u i

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H :=
  exists_flipSolution_of_involution hG σ hord

example :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        ∃ σ : SimpleGraph.Aut G, orderOf σ = 2) ↔
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H :=
  exists_involution_iff_exists_flipSolution

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) = 1 ∨
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H :=
  card_aut_eq_one_or_exists_flipSolution hG

example :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        Nat.card (SimpleGraph.Aut G) ≠ 1) ↔
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H :=
  exists_nontrivial_aut_iff_exists_flipSolution

example {V : Type*} [Fintype V] [DecidableEq V] (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    Nat.card (K ≃g K) = 1 ∨
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H :=
  card_graphAut_eq_one_or_exists_flipSolution K h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r :=
  exists_involutionData hG σ hord

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S :=
  exists_signedData hG σ hord

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) = 1 ∨ ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S :=
  card_aut_eq_one_or_exists_signedData hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (hno : ∀ S : Fin 49 → Fin 49 → ℤ, ¬ SignedData S) :
    Nat.card (SimpleGraph.Aut G) = 1 :=
  card_aut_eq_one_of_no_signedData hG hno

example {V : Type*} [Fintype V] [DecidableEq V] (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    Nat.card (K ≃g K) = 1 ∨ ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S :=
  card_graphAut_eq_one_or_exists_signedData K h

example {P X : Fin 49 → Fin 49 → ℕ} {r : Fin 49 → ℕ} (h : InvolutionData P X r) :
    ∃ (K : SimpleGraph OV) (_ : DecidableRel K.Adj), IsConway99 K ∧
      ∃ τ : SimpleGraph.Aut K, orderOf τ = 2 :=
  exists_involution_of_involutionData h

example :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        Nat.card (SimpleGraph.Aut G) ≠ 1) ↔
      ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r :=
  exists_nontrivial_aut_iff_exists_involutionData

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ((Finset.univ.filter fun φ : Fin 6 → V => Function.Injective φ ∧
      ∀ i j : Fin 6, i < j →
        (G.Adj (φ i) (φ j) ↔ (([0, 1, 3, 1, 10, 28] : List ℕ).getD j 0).testBit i = true)).card :
      ℤ) ≤ 10235 :=
  cnt_prism_le hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ((G.triangleFinset.powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
      Disjoint L M ∧ ((L ×ˢ M).filter fun e => G.Adj e.1 e.2).card = 3).card ≤ 852 :=
  card_trianglePairs_three_le hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    1602 ≤ ((G.triangleFinset.powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
      Disjoint L M ∧ ((L ×ˢ M).filter fun e => G.Adj e.1 e.2).card = 2).card :=
  card_trianglePairs_two_ge hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {z : V → ℤ}
    (hz : ∀ v, ∑ w, G.adjMatrix ℤ v w * z w = -4 * z v) (h0 : z ≠ 0)
    (hmod : ∀ u v, (3 : ℤ) ∣ z u - z v) : 126 ≤ ∑ v, z v ^ 2 :=
  norm_ge_of_congruent hG hz h0 hmod

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {z w : V → ℤ}
    (hz : ∀ v, ∑ u, G.adjMatrix ℤ v u * z u = -4 * z v)
    (hw : ∀ v, ∑ u, G.adjMatrix ℤ v u * w u = -4 * w v)
    (hzm : ∀ u v, (3 : ℤ) ∣ z u - z v) (hwm : ∀ u v, (3 : ℤ) ∣ w u - w v)
    (hzn : ∑ v, z v ^ 2 = 126) (hwn : ∑ v, w v ^ 2 = 126)
    (hint : (63 : ℤ) ∣ ∑ v, z v * w v) : ∑ v, z v * w v = 0 ∨ z = w ∨ z = -w :=
  lattice_roots_orthogonal hG hz hw hzm hwm hzn hwn hint

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (z : Fin 4 → V → ℤ)
    (hz : ∀ i v, ∑ u, G.adjMatrix ℤ v u * z i u = -4 * z i v)
    (hmod : ∀ i u v, (3 : ℤ) ∣ z i u - z i v) (hnorm : ∀ i, ∑ v, z i v ^ 2 = 126)
    (hint : ∀ i j, (63 : ℤ) ∣ ∑ v, z i v * z j v)
    (hne : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) : False :=
  no_four_lattice_roots hG z hz hmod hnorm hint hne

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {c c' : V → ℤ} {k k' : ℤ} (hk : ∑ v, c v = 3 * k)
    (hk' : ∑ v, c' v = 3 * k') :
    (∀ v, ∑ w, G.adjMatrix ℤ v w * canonicalVector G c k w = -4 * canonicalVector G c k v) ∧
    (∀ u v, (3 : ℤ) ∣ canonicalVector G c k u - canonicalVector G c k v) ∧
    (63 : ℤ) ∣ ∑ v, canonicalVector G c k v * canonicalVector G c' k' v ∧
    (126 : ℤ) ∣ ∑ v, canonicalVector G c k v ^ 2 :=
  ⟨(canonicalVector_congruent hG hk).1, (canonicalVector_congruent hG hk).2,
    canonical_pairs_dual hG hk (canonicalVector_congruent hG hk'), canonical_even hG hk⟩

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {x : V → ℚ}
    (hx : ∀ v, ∑ w, (G.adjMatrix ℚ v w) * x w = -4 * x v)
    (hint : ∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
      ∃ m : ℤ, ∑ v, (canonicalVector G c k v : ℚ) * x v = 63 * m) :
    ∃ z : V → ℤ, IsCongruentEigen G z ∧ ∀ v, x v = z v :=
  dual_congruent hG hx hint

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {z : V → ℤ} (hz : IsCongruentEigen G z) :
    ∃ c : V → ℤ, ∃ k : ℤ, ∑ v, c v = 3 * k ∧ ∀ v, canonicalVector G c k v = 7 * z v :=
  seven_mul_mem hG hz

example (m : ℕ) (hm : 0 < m) :
    ∑ x : Fin (2 * m), Complex.exp (Real.pi * Complex.I * (x : ℕ) ^ 2 / ((2 * m : ℕ) : ℂ)) =
      (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I / 4) :=
  gauss_sum_even_eq m hm

example {V : Type*} [Fintype V] [DecidableEq V] (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    (((K.cliqueFinset 3).powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
      Disjoint L M ∧ ((L ×ˢ M).filter fun e => K.Adj e.1 e.2).card = 3).card ≤ 852 ∧
    1602 ≤ (((K.cliqueFinset 3).powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
      Disjoint L M ∧ ((L ×ˢ M).filter fun e => K.Adj e.1 e.2).card = 2).card :=
  ⟨card_cliquePairs_three_le K h, card_cliquePairs_two_ge K h⟩

example {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hs : Q.transpose = Q) (hd : ∀ i, (2 : ℤ) ∣ Q i i)
    (hpd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ Q.mulVec v) (hdet : Q.det ≠ 0) :
    0 < Q.det ∧ gauss Q = (Real.sqrt (Q.det : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * n / 4) :=
  milgram ⟨hs, hdet, hd⟩ hpd

example {n : ℕ} (hn : n % 8 = 4) (Q R : Matrix (Fin n) (Fin n) ℤ) (h : SevenData Q R) :
    ∃ (Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℚ)
      (Kinv : Matrix (Fin n) (Fin n) ℤ), SevenData Q₁ R₁ ∧
      toRat Q₁ = K.transpose * toRat Q * K ∧ K * toRat Kinv = 1 ∧ Q₁.det = 49 :=
  exists_det_49 hn h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ∃ m : Fin 44 → V → ℚ,
      (∀ i v, ∑ w, G.adjMatrix ℚ v w * m i w = -4 * m i v) ∧
      (∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
        ∃ a : Fin 44 → ℤ, ∀ v, (canonicalVector G c k v : ℚ) = ∑ i, (a i : ℚ) * m i v) ∧
      (∀ i j, ∃ t : ℤ, ∑ v, m i v * m j v = 63 * t) ∧
      (∀ i, ∃ t : ℤ, ∑ v, m i v * m i v = 126 * t) ∧
      (Matrix.of fun i j => (∑ v, m i v * m j v) / 63).det = 49 :=
  rannou_det_49 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    ∃ m : Fin 44 → V → ℚ,
      (∀ i v, ∑ w, G.adjMatrix ℚ v w * m i w = -4 * m i v) ∧
      (∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
        ∃ a : Fin 44 → ℤ, ∀ v, (canonicalVector G c k v : ℚ) = ∑ i, (a i : ℚ) * m i v) ∧
      (∀ i j, ∃ t : ℤ, ∑ v, m i v * m j v = 63 * t) ∧
      (∀ i, ∃ t : ℤ, ∑ v, m i v * m i v = 126 * t) ∧
      (Matrix.of fun i j => (∑ v, m i v * m j v) / 63).det = 49 ∧
      (∀ x : V → ℚ, (∀ v, ∑ w, G.adjMatrix ℚ v w * x w = -4 * x v) →
        (∀ j, ∃ t : ℤ, ∑ v, x v * m j v = 63 * t) → x ≠ 0 → 126 ≤ ∑ v, x v ^ 2) ∧
      (∀ a b : Fin 44 → ℤ, ∑ v, (∑ i, (a i : ℚ) * m i v) ^ 2 = 126 →
        ∑ v, (∑ i, (b i : ℚ) * m i v) ^ 2 = 126 →
        ∑ v, (∑ i, (a i : ℚ) * m i v) * (∑ i, (b i : ℚ) * m i v) = 0 ∨
        ((fun v => ∑ i, (a i : ℚ) * m i v) = fun v => ∑ i, (b i : ℚ) * m i v) ∨
        ((fun v => ∑ i, (a i : ℚ) * m i v) = fun v => -∑ i, (b i : ℚ) * m i v)) ∧
      (∀ a : Fin 4 → Fin 44 → ℤ,
        (∀ k, ∑ v, (∑ i, (a k i : ℚ) * m i v) ^ 2 = 126) →
        ∃ k l, k ≠ l ∧ (((fun v => ∑ i, (a k i : ℚ) * m i v) = fun v => ∑ i, (a l i : ℚ) * m i v) ∨
          ((fun v => ∑ i, (a k i : ℚ) * m i v) = fun v => -∑ i, (a l i : ℚ) * m i v))) :=
  rannou_det_49_dual hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) (φ : V → ℤ)
    (hφ : IsEigenvector G φ) (hodd : ∀ v, φ (σ v) = -φ v) (h0 : φ ≠ 0) :
    16 ≤ ∑ v, φ v ^ 2 :=
  odd_eigenvector_norm hG hord hφ hodd h0

example (S : Fin 49 → Fin 49 → ℤ) (h : SignedData S) :
    Module.finrank ℚ (Module.End.eigenspace (signedRat S).mulVecLin 3) = 27 ∧
      Module.finrank ℚ (Module.End.eigenspace (signedRat S).mulVecLin (-4)) = 22 :=
  h.finrank_eigenspace

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (L M K : Triangle G) (dLM : Disjoint L.1 M.1) (dMK : Disjoint M.1 K.1)
    (dLK : Disjoint L.1 K.1) (cLM : crossEdges G L.1 M.1 = 3) (cMK : crossEdges G M.1 K.1 = 3)
    (cLK : crossEdges G L.1 K.1 = 3) (v : V) :
    profile G v L + profile G v M + profile G v K = 0 :=
  tripleVector_grid hG L M K dLM dMK dLK cLM cMK cLK v

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (L M K : Fin 4 → Triangle G)
    (h : ∀ i, RootTriple G (L i) (M i) (K i)) :
    ∃ i j, i ≠ j ∧ ((fun v => profile G v (L i) + profile G v (M i) + profile G v (K i)) =
        (fun v => profile G v (L j) + profile G v (M j) + profile G v (K j)) ∨
      (fun v => profile G v (L i) + profile G v (M i) + profile G v (K i)) =
        -(fun v => profile G v (L j) + profile G v (M j) + profile G v (K j))) :=
  no_four_root_triples hG L M K h

example {V : Type*} [Fintype V] [DecidableEq V] (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) (σ : K ≃g K) (hord : orderOf σ = 2) (φ : V → ℤ)
    (hφ : ∀ v, ∑ w, K.adjMatrix ℤ v w * φ w = -4 * φ v) (hodd : ∀ v, φ (σ v) = -φ v)
    (h0 : φ ≠ 0) : 16 ≤ ∑ v, φ v ^ 2 :=
  graph_odd_eigenvector_norm K h σ hord φ hφ hodd h0

example (S : Fin 49 → Fin 49 → ℤ) (h : SignedData S) (hs : (∑ a, ∑ b, S a b) % 8 = 1) :
    ∃ (B : Matrix (Fin 49) (Fin 22) ℤ) (Q : Matrix (Fin 22) (Fin 22) ℤ),
      (∃ Xm, B = signedH S * Xm) ∧ (∃ Ym, signedH S = B * Ym) ∧ (∀ v, B *ᵥ v = 0 → v = 0) ∧
      Bᵀ * B = (7 : ℤ) • Q ∧ Q.det = 7 ^ (22 - signedSevenRank S) ∧
      Even (signedSevenRank S) ∧ signedSevenRank S ≤ 20 ∧
      (∀ (Q₁ : Matrix (Fin 22) (Fin 22) ℤ) (K : Matrix (Fin 22) (Fin 22) ℚ)
        (Kinv : Matrix (Fin 22) (Fin 22) ℤ), toRat Q₁ = Kᵀ * toRat Q * K →
          K * toRat Kinv = 1 → Q₁.det.natAbs ≠ 1) ∧
      ∃ (Q₁ R₁ : Matrix (Fin 22) (Fin 22) ℤ) (K : Matrix (Fin 22) (Fin 22) ℚ)
        (Kinv : Matrix (Fin 22) (Fin 22) ℤ), toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧
        Q₁ * R₁ = (7 : ℤ) • 1 ∧ Q₁.det = 49 ∧
        ∀ y, (7 : ℤ) ∣ y ⬝ᵥ (R₁ *ᵥ y) → ∀ j, (7 : ℤ) ∣ (R₁ *ᵥ y) j :=
  h.lattice hs

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S ∧ (∑ a, ∑ b, S a b) % 8 = 1 :=
  exists_signedData_mod_eight hG σ hord

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v) (θ τ c : ℝ)
    (hs : θ + τ = (lam : ℝ) - mu) (hp : θ * τ = (mu : ℝ) - k) (hk : (k : ℝ) - θ ≠ 0)
    (hc : c * ((k : ℝ) - θ) = mu) (g : V → ℝ) :
    0 ≤ (θ - τ) * (g ⬝ᵥ (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) -
      c • (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ)) *ᵥ g) :=
  srg_form_nonneg hG hv θ τ c hs hp hk hc g

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : V → ℝ) :
    0 ≤ ∑ x, ∑ w, g x * g w * (if x = w then (28 : ℝ) else if G.Adj x w then -8 else 1) :=
  form_neg_four_nonneg hG g

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : V → ℝ) :
    0 ≤ ∑ x, ∑ w, g x * g w * (if x = w then (42 : ℝ) else if G.Adj x w then 9 else -2) :=
  form_three_nonneg hG g

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (L M K : Triangle G) (dLM : Disjoint L.1 M.1) (dLK : Disjoint L.1 K.1)
    (dMK : Disjoint M.1 K.1) (cLM : crossEdges G L.1 M.1 = 3) (cLK : crossEdges G L.1 K.1 = 0)
    (cMK : crossEdges G M.1 K.1 = 0) :
    ∑ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v) ^ 2 = 252 :=
  sum_sq_prism_far hG L M K dLM dLK dMK cLM cLK cMK

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (L M K J : Triangle G) (dLM : Disjoint L.1 M.1) (dKJ : Disjoint K.1 J.1)
    (dLK : Disjoint L.1 K.1) (dLJ : Disjoint L.1 J.1) (dMK : Disjoint M.1 K.1)
    (dMJ : Disjoint M.1 J.1) (cLM : crossEdges G L.1 M.1 = 2) (cKJ : crossEdges G K.1 J.1 = 2)
    (cLK : crossEdges G L.1 K.1 = 0) (cLJ : crossEdges G L.1 J.1 = 0)
    (cMK : crossEdges G M.1 K.1 = 0) (cMJ : crossEdges G M.1 J.1 = 0) :
    ∑ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v -
        triangleVector G J v) ^ 2 = 252 :=
  sum_sq_far_pairs hG L M K J dLM dKJ dLK dLJ dMK dMJ cLM cKJ cLK cLJ cMK cMJ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L M K : Triangle G) (v : V) : (3 : ℤ) ∣ tripleVector G L M K v :=
  tripleVector_dvd L M K v

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (L M K J : Triangle G) (dLM : Disjoint L.1 M.1) (dKJ : Disjoint K.1 J.1)
    (dLK : Disjoint L.1 K.1) (dLJ : Disjoint L.1 J.1) (dMK : Disjoint M.1 K.1)
    (dMJ : Disjoint M.1 J.1) (cLM : crossEdges G L.1 M.1 = 3) (cKJ : crossEdges G K.1 J.1 = 3)
    (cLK : crossEdges G L.1 K.1 = 0) (cLJ : crossEdges G L.1 J.1 = 0)
    (cMK : crossEdges G M.1 K.1 = 0) (cMJ : crossEdges G M.1 J.1 = 0) (v : V) :
    triangleVector G L v + triangleVector G M v = triangleVector G K v + triangleVector G J v :=
  far_prisms_eq hG L M K J dLM dKJ dLK dLJ dMK dMJ cLM cKJ cLK cLJ cMK cMJ v

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (L M K J : Triangle G) (dLM : Disjoint L.1 M.1) (dKJ : Disjoint K.1 J.1)
    (dLK : Disjoint L.1 K.1) (dLJ : Disjoint L.1 J.1) (dMK : Disjoint M.1 K.1)
    (dMJ : Disjoint M.1 J.1) (cLM : crossEdges G L.1 M.1 = 3) (cKJ : crossEdges G K.1 J.1 = 3)
    (cLK : crossEdges G L.1 K.1 = 0) (cLJ : crossEdges G L.1 J.1 = 0)
    (cMK : crossEdges G M.1 K.1 = 0) (cMJ : crossEdges G M.1 J.1 = 0) (v : V) (hL : v ∉ L.1)
    (hM : v ∉ M.1) (hK : v ∉ K.1) (hJ : v ∉ J.1) :
    neighborsIn G v L.1 + neighborsIn G v M.1 = neighborsIn G v K.1 + neighborsIn G v J.1 :=
  far_prisms_neighbors hG L M K J dLM dKJ dLK dLJ dMK dMJ cLM cKJ cLK cLJ cMK cMJ v hL hM hK hJ

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (M : Triangle G) {p : ℕ} (L : Fin p → Triangle G)
    (hd : ∀ i, Disjoint M.1 (L i).1) (hc : ∀ i, crossEdges G M.1 (L i).1 = 3)
    (hdd : ∀ i j, i ≠ j → Disjoint (L i).1 (L j).1) :
    ∑ i, ∑ j, (if i = j then 0 else crossEdges G (L i).1 (L j).1) ≤ 3 * p :=
  star_edges hG M L hd hc hdd

end Conway99.Audit

#print axioms Conway99.IsStronglyRegular.iso_congr
#print axioms Conway99.IsConway99.iso_congr
#print axioms Conway99.conway99Problem_of_isConway99

#print axioms Conway99.sum_degree_eq_two_mul_card_edgeFinset
#print axioms Conway99.three_mul_card_triangleFinset_eq_card_edgeFinset
#print axioms Conway99.srg_param_eq
#print axioms Conway99.srg_adj_sq
#print axioms Conway99.srg_adj_mulVec_ones
#print axioms Conway99.srg_adj_quadratic_on_orth
#print axioms Conway99.srg_spectral_decomp
#print axioms Conway99.srg_multiplicity_integrality
#print axioms Conway99.srg_impossible_of_spectral_obstruction
#print axioms Conway99.conway99_minpoly_on_orth
#print axioms Conway99.conway99_spectrum
#print axioms Conway99.conway99_krein_and_absolute_bounds
#print axioms Conway99.conway99_local_structure

#print axioms Conway99.order_99_sylow_prod_equiv
#print axioms Conway99.order_99_is_abelian
#print axioms Conway99.no_cayley_conway99

#print axioms Conway99.regular_of_commonNeighbors_const_ge_two
#print axioms Conway99.isStronglyRegular_of_commonNeighbors_const_ge_two
#print axioms Conway99.no_srg_19_6_1_2
#print axioms Conway99.no_srg_33_8_1_2
#print axioms Conway99.no_srg_51_10_1_2
#print axioms Conway99.no_srg_73_12_1_2
#print axioms Conway99.card_of_lam1_mu2_le_99
#print axioms Conway99.fixed_subgraph_conway99
#print axioms Conway99.fixed_card_of_odd_prime_aut
#print axioms Conway99.prime_order_aut_mem
#print axioms Conway99.fixed_card_exact_of_prime_order
#print axioms Conway99.no_prime_dvd_aut_card_ge_13
#print axioms Conway99.rookGraph3_isSRG
#print axioms Conway99.exists_srg_9_4_1_2

#print axioms Conway99.conway99Problem_iff_exists_isSRGWith
#print axioms Conway99.conway99Problem_iff_locallyLinear
#print axioms Conway99.two_mul_card_pred_eq_degree_sq
#print axioms Conway99.degree_mem_of_srg_lam1_mu2
#print axioms Conway99.card_degree_mem_of_srg_lam1_mu2
#print axioms Conway99.prime_order_dvd_card_sub_fixed
#print axioms Conway99.involution_trace_congruence
#print axioms Conway99.fixed_vertex_identity
#print axioms Conway99.card_fixed_mem_of_no_swapped
#print axioms Conway99.involution_fixed_structure
#print axioms Conway99.card_fixedNeighbors_modEq
#print axioms Conway99.fixed_card_of_order_three
#print axioms Conway99.involution_antipodal_quadrangles
#print axioms Conway99.commonNeighbors_isNonadjacentNeighborPair
#print axioms Conway99.commonNeighbors_injOn_nonNeighbors
#print axioms Conway99.exists_nonNeighbor_of_nonadjacentNeighborPair
#print axioms Conway99.grid_outside_neighbor_card
#print axioms Conway99.exists_equiv_of_involution
#print axioms Conway99.hangingGraph_isStronglyRegular_iff
#print axioms Conway99.exists_hangingConds_of_isConway99
#print axioms Conway99.conway99Problem_iff_hangingConds
#print axioms Conway99.conway99Problem_iff_exists_hangingSolution
#print axioms Conway99.cyclic_trace_identity
#print axioms Conway99.fixed_of_common_fixed
#print axioms Conway99.card_fixedNeighbors_of_nine_fixed
#print axioms Conway99.exists_fixed_neighbor_of_nine_fixed
#print axioms Conway99.not_adj_image_of_order_five
#print axioms Conway99.orderOf_ne_five
#print axioms Conway99.prime_dvd_card_aut_mem
#print axioms Conway99.orderOf_ne_four
#print axioms Conway99.eq_of_commuting_involutions
#print axioms Conway99.not_four_dvd_card_aut
#print axioms Conway99.not_121_dvd_card_aut
#print axioms Conway99.not_49_dvd_card_aut
#print axioms Conway99.exists_moved_of_card_nine
#print axioms Conway99.not_81_dvd_card_aut
#print axioms Conway99.card_aut_dvd
#print axioms Conway99.OrbitSearch.search_eq_false
#print axioms Conway99.OrbitSearch.search_true
#print axioms Conway99.not_isOrbitMatrix
#print axioms Conway99.exists_shift_equiv
#print axioms Conway99.shiftCount_quadratic
#print axioms Conway99.no_symmetric_four_set
#print axioms Conway99.sum_shiftCount_self
#print axioms Conway99.no_shiftInvariant_conway99
#print axioms Conway99.orderOf_ne_eleven
#print axioms Conway99.prime_dvd_card_aut_mem_three
#print axioms Conway99.card_aut_dvd_378
#print axioms Conway99.card_fixedFinset_le_three
#print axioms Conway99.eq_one_of_fixes_neighbors
#print axioms Conway99.eq_of_involutions_fixing
#print axioms Conway99.not_commute_of_order_seven_three
#print axioms Conway99.orderOf_ne_twentyone
#print axioms Conway99.not_inverts_of_order_seven
#print axioms Conway99.card_stabilizer_dvd
#print axioms Conway99.card_sylow_seven
#print axioms Conway99.not_nine_dvd_of_seven_dvd
#print axioms Conway99.fixes_of_order_seven
#print axioms Conway99.commute_of_order_seven_two
#print axioms Conway99.card_aut_dvd_54_or_42
#print axioms Conway99.exists_orbitChart
#print axioms Conway99.OrbitChart.sum_R
#print axioms Conway99.OrbitChart.quadratic
#print axioms Conway99.OrbitChart.card_moved_pow
#print axioms Conway99.four_parity14
#print axioms Conway99.no_fourteen_matrix
#print axioms Conway99.trace_fourteen
#print axioms Conway99.diag_fourteen
#print axioms Conway99.orderOf_ne_fourteen
#print axioms Conway99.not_fourteen_dvd_card_aut
#print axioms Conway99.card_aut_dvd_54_or_21
#print axioms Conway99.mulVec_eq_zero_of_form_eq_zero
#print axioms Conway99.entry_eq_of_trace
#print axioms Conway99.GramSearch.model_psd
#print axioms Conway99.GramSearch.model_iso
#print axioms Conway99.GramSearch.model_cs
#print axioms Conway99.GramSearch.model_rank
#print axioms Conway99.GramSearch.not_model
#print axioms Conway99.GramSearch.exists_model
#print axioms Conway99.seven_orbit_matrix
#print axioms Conway99.SevenGram.OrbitData.gram0_mul
#print axioms Conway99.SevenGram.OrbitData.gram14_mul
#print axioms Conway99.SevenGram.trace0_false
#print axioms Conway99.SevenGram.trace14_false
#print axioms Conway99.SevenGram.Traceless.search
#print axioms Conway99.SevenGram.Pattern016.search
#print axioms Conway99.SevenGram.Pattern025.search
#print axioms Conway99.SevenGram.Pattern034.search
#print axioms Conway99.SevenGram.Pattern115.search
#print axioms Conway99.SevenGram.Pattern124.search
#print axioms Conway99.SevenGram.Pattern133.search
#print axioms Conway99.SevenGram.Pattern223.search
#print axioms Conway99.SevenGram.Pattern232.search
#print axioms Conway99.SevenGram.Pattern331.search
#print axioms Conway99.seven_search
#print axioms Conway99.orderOf_ne_seven
#print axioms Conway99.not_seven_dvd_card_aut
#print axioms Conway99.card_aut_dvd_54
#print axioms Conway99.sum_card_fixed_pow
#print axioms Conway99.fixedFinset_pow_nine
#print axioms Conway99.nine_orbit_matrix
#print axioms Conway99.NineGram.OrbitData.gram_mul
#print axioms Conway99.NineGram.nine_false
#print axioms Conway99.NineGram.Cyclic.search
#print axioms Conway99.orderOf_ne_nine
#print axioms Conway99.orderOf_mem
#print axioms Conway99.pow_six_eq_one
#print axioms Conway99.card_stabilizer_dvd_six
#print axioms Conway99.card_graphAut_dvd_54
#print axioms Conway99.orderOf_graphAut_mem
#print axioms Conway99.card_filter_adj_eq_one_of_nine
#print axioms Conway99.FreeChart.quadratic
#print axioms Conway99.FreeChart.card_moved
#print axioms Conway99.FreeChart.first_moment
#print axioms Conway99.exists_freeChart_plane
#print axioms Conway99.FreeChart.count_spec
#print axioms Conway99.FreeChart.sixteen_le_trace
#print axioms Conway99.FreeChart.trace_mod
#print axioms Conway99.FreeChart.clique_false
#print axioms Conway99.PlaneGram.OrbitData.gram_mul
#print axioms Conway99.PlaneGram.OrbitData.trace_mem
#print axioms Conway99.PlaneGram.plane_pattern
#print axioms Conway99.PlaneGram.rank_four_false
#print axioms Conway99.PlaneGram.rank_two_false
#print axioms Conway99.PlaneGram.OrbitData.all_one
#print axioms Conway99.PlaneGram.orbitData_of_chart
#print axioms Conway99.PlaneGram.free_chart_false
#print axioms Conway99.PlaneGram.exists_fixed_of_search
#print axioms Conway99.PlaneGram.Zeros1.search
#print axioms Conway99.PlaneGram.Zeros2.search
#print axioms Conway99.PlaneGram.Zeros3.search
#print axioms Conway99.PlaneGram.Zeros4.search
#print axioms Conway99.plane_search
#print axioms Conway99.exists_fixed_plane
#print axioms Conway99.exists_fixed_of_commute
#print axioms Conway99.exists_fixed_of_card_nine
#print axioms Conway99.card_free_of_card_nine
#print axioms Conway99.plane_burnside
#print axioms Conway99.card_fixedFinset_of_pow_three
#print axioms Conway99.fixed_of_free_commute
#print axioms Conway99.card_stabilizer_dvd_three
#print axioms Conway99.fixedFinset_central_eq_empty
#print axioms Conway99.subgroup_27_false
#print axioms Conway99.not_27_dvd_card_aut
#print axioms Conway99.card_aut_dvd_18
#print axioms Conway99.card_graphAut_dvd_18
#print axioms Conway99.exists_fixed_graphAut_of_card_nine
#print axioms Conway99.FreeChart.trace_count
#print axioms Conway99.LineSetup.clique
#print axioms Conway99.LineSetup.no_cross
#print axioms Conway99.LineSetup.B_le_one
#print axioms Conway99.LineSetup.row
#print axioms Conway99.LineSetup.quad
#print axioms Conway99.LineSetup.colB
#print axioms Conway99.LineSetup.pairB
#print axioms Conway99.LineSetup.cross
#print axioms Conway99.LineSetup.trace_mod
#print axioms Conway99.LineSetup.card_orbits
#print axioms Conway99.LineGram.identity_one
#print axioms Conway99.LineGram.identity_two
#print axioms Conway99.LineGram.OrbitData.gram1_mul
#print axioms Conway99.LineGram.OrbitData.gram2_mul
#print axioms Conway99.LineGram.OrbitData.gram2_trace
#print axioms Conway99.LineGram.OrbitData.gram2_sum
#print axioms Conway99.LineGram.OrbitData.diag_mem
#print axioms Conway99.LineGram.OrbitData.trace_mem
#print axioms Conway99.LineGram.OrbitData.pat_counts
#print axioms Conway99.LineGram.OrbitData.trace_ne_sixteen
#print axioms Conway99.LineGram.OrbitData.line_pattern
#print axioms Conway99.LineGram.line_false
#print axioms Conway99.LineGram.Triple0None.search
#print axioms Conway99.LineGram.Triple1None.search
#print axioms Conway99.LineGram.Triple1First.search
#print axioms Conway99.LineGram.Triple1Second.search
#print axioms Conway99.LineGram.Triple1Third.search
#print axioms Conway99.LineGram.Triple1All.search
#print axioms Conway99.LineGram.Triple2None.search
#print axioms Conway99.LineGram.Triple2First.search
#print axioms Conway99.LineGram.Triple2Second.search
#print axioms Conway99.LineGram.Triple2Third.search
#print axioms Conway99.LineGram.Triple2All.search
#print axioms Conway99.line_search
#print axioms Conway99.LineSetup.orbitData
#print axioms Conway99.commute_line_false
#print axioms Conway99.subgroup_nine_false
#print axioms Conway99.not_nine_dvd_card_aut
#print axioms Conway99.card_aut_dvd_six
#print axioms Conway99.card_graphAut_dvd_six
#print axioms Conway99.adj_of_fixed_of_pow_three
#print axioms Conway99.order_six_structure
#print axioms Conway99.card_aut_le_six
#print axioms Conway99.card_le_six_of_subset_orbit
#print axioms Conway99.seventeen_le_card_of_meets_orbits
#print axioms Conway99.exists_not_mapped
#print axioms Conway99.graphAut_card_le_six_of_subset_orbit
#print axioms Conway99.graphAut_seventeen_le_card_of_meets_orbits
#print axioms Conway99.graphAut_exists_not_mapped
#print axioms Conway99.exists_freeChart
#print axioms Conway99.exists_sixData
#print axioms Conway99.SixSearch.not_canon
#print axioms Conway99.SixData.exists_canon
#print axioms Conway99.SixSearch.step_two
#print axioms Conway99.SixSearch.third_false
#print axioms Conway99.SixSearch.search_false
#print axioms Conway99.SixData.false
#print axioms Conway99.orderOf_ne_six
#print axioms Conway99.orderOf_mem_three
#print axioms Conway99.not_commute_of_order_two_three
#print axioms Conway99.not_isCyclic_of_card_six
#print axioms Conway99.fixedFinset_eq_empty_of_inverted
#print axioms Conway99.conj_eq_inv_of_order_two_three
#print axioms Conway99.fixedFinset_eq_empty_of_order_two_three
#print axioms Conway99.orderOf_graphAut_ne_six
#print axioms Conway99.orderOf_graphAut_mem_three
#print axioms Conway99.card_aut_eq_three_of_fixed
#print axioms Conway99.card_aut_le_three_of_commutative
#print axioms Conway99.involution_adj_iff
#print axioms Conway99.exists_dihedralData
#print axioms Conway99.sum_involution_split
#print axioms Conway99.DihedralData.pairData
#print axioms Conway99.exists_pairData
#print axioms Conway99.card_aut_le_three_of_pairData_false
#print axioms Conway99.not_commute_graphAut_of_order_two_three
#print axioms Conway99.not_isCyclic_graphAut_of_card_six
#print axioms Conway99.card_graphAut_le_three_of_commutative
#print axioms Conway99.exists_pairData_of_graphAut
#print axioms Conway99.card_graphAut_le_three_of_pairData_false
#print axioms Conway99.three_dvd_card_fixedTriangles
#print axioms Conway99.card_moved_eq_three_mul
#print axioms Conway99.card_fixedTriangles_of_free
#print axioms Conway99.exists_dihedralData_lines
#print axioms Conway99.exists_pairData_lines
#print axioms Conway99.PairData.forced_row
#print axioms Conway99.PairData.one_false
#print axioms Conway99.exists_pairData_zero
#print axioms Conway99.card_aut_le_three_of_pairData_zero_false
#print axioms Conway99.card_moved_add_three
#print axioms Conway99.card_fixedTriangles_of_fixed
#print axioms Conway99.card_fixedTriangles_of_orderOf_three
#print axioms Conway99.dihedralChart_sum_diag
#print axioms Conway99.not_adj_fixed_of_order_two_three
#print axioms Conway99.exists_pairData_zero_of_graphAut
#print axioms Conway99.card_graphAut_le_three_of_pairData_zero_false
#print axioms Conway99.not_adj_fixed_of_involutions
#print axioms Conway99.PairData.sumData
#print axioms Conway99.SumData.zero_row
#print axioms Conway99.exists_sumData_zero
#print axioms Conway99.card_aut_le_three_of_sumData_zero_false
#print axioms Conway99.SumSearch.not_canon
#print axioms Conway99.SumData.exists_canon
#print axioms Conway99.SumSearch.step_one
#print axioms Conway99.SumSearch.second_false
#print axioms Conway99.SumSearch.search_false
#print axioms Conway99.SumData.zero_false
#print axioms Conway99.orderOf_two_three_false
#print axioms Conway99.card_aut_le_three
#print axioms Conway99.card_aut_mem_three
#print axioms Conway99.card_graphAut_le_three
#print axioms Conway99.card_graphAut_mem_three
#print axioms Conway99.exists_kernel_basis
#print axioms Conway99.exists_gram_cofactor
#print axioms Conway99.Eis.exists_int_of_gram
#print axioms Conway99.gram_det_compare
#print axioms Conway99.valuation_clash
#print axioms Conway99.orbit_clash
#print axioms Conway99.shift_clash
#print axioms Conway99.orderOf_ne_three
#print axioms Conway99.not_three_dvd_card_aut
#print axioms Conway99.card_aut_dvd_two
#print axioms Conway99.card_graphAut_dvd_two
#print axioms Conway99.orderOf_graphAut_ne_three
#print axioms Conway99.triangleGram_sq
#print axioms Conway99.profile_gram
#print axioms Conway99.gram_values
#print axioms Conway99.gramMoment_ge
#print axioms Conway99.trianglePairs_identity
#print axioms Conway99.trianglePairs_two_ge
#print axioms Conway99.trianglePairs_three_le
#print axioms Conway99.finrank_nonNeighbor_eigenspace
#print axioms Conway99.trace_nonNeighbor_cube
#print axioms Conway99.exists_hangingIso
#print axioms Conway99.hanging_involution_flip
#print axioms Conway99.exists_flipSolution_of_involution
#print axioms Conway99.exists_involution_of_flipSolution
#print axioms Conway99.exists_involution_iff_exists_flipSolution
#print axioms Conway99.card_aut_eq_one_or_exists_flipSolution
#print axioms Conway99.card_aut_eq_one_of_no_flipSolution
#print axioms Conway99.exists_nontrivial_aut_iff_exists_flipSolution
#print axioms Conway99.card_graphAut_eq_one_or_exists_flipSolution
#print axioms Conway99.sum_adj_mul_adj
#print axioms Conway99.exists_involutionData
#print axioms Conway99.InvolutionData.signed
#print axioms Conway99.InvolutionData.signedData
#print axioms Conway99.exists_signedData
#print axioms Conway99.card_aut_eq_one_or_exists_involution
#print axioms Conway99.card_aut_eq_one_or_exists_involutionData
#print axioms Conway99.card_aut_eq_one_or_exists_signedData
#print axioms Conway99.card_aut_eq_one_of_no_signedData
#print axioms Conway99.card_graphAut_eq_one_or_exists_signedData
#print axioms Conway99.orbitInd_sum
#print axioms Conway99.orbitGraph_isConway99
#print axioms Conway99.exists_involution_of_involutionData
#print axioms Conway99.exists_involution_iff_exists_involutionData
#print axioms Conway99.exists_flipSolution_iff_exists_involutionData
#print axioms Conway99.exists_nontrivial_aut_iff_exists_involutionData
#print axioms Conway99.cnt_relabel
#print axioms Conway99.cnt_bad
#print axioms Conway99.sum_cnt_snoc
#print axioms Conway99.cnt_ext_zero
#print axioms Conway99.cnt_ext_one
#print axioms Conway99.cnt_ext_two
#print axioms Conway99.sum_ext_list
#print axioms Conway99.prism_count_identity
#print axioms Conway99.cnt_prism_le
#print axioms Conway99.exists_prism_copy
#print axioms Conway99.twelve_mul_trianglePairs_le
#print axioms Conway99.card_trianglePairs_three_le
#print axioms Conway99.card_trianglePairs_two_ge
#print axioms Conway99.IsEigenvector.fourteen_le
#print axioms Conway99.norm_ge_of_congruent
#print axioms Conway99.IsRoot.values
#print axioms Conway99.root_inner
#print axioms Conway99.root_pair_structure
#print axioms Conway99.root_support
#print axioms Conway99.RootFrame.sum_excess
#print axioms Conway99.RootFrame.exists_zero
#print axioms Conway99.RootFrame.zero_neighbors
#print axioms Conway99.ZeroConfig.no_reverse
#print axioms Conway99.ZeroConfig.common_reverse
#print axioms Conway99.ZeroConfig.false
#print axioms Conway99.RootFrame.false
#print axioms Conway99.lattice_roots_orthogonal
#print axioms Conway99.no_four_lattice_roots
#print axioms Conway99.canonicalVector_congruent
#print axioms Conway99.canonical_pairs_dual
#print axioms Conway99.canonical_gram
#print axioms Conway99.canonical_even
#print axioms Conway99.seven_mul_mem
#print axioms Conway99.dual_congruent
#print axioms Conway99.dual_minimum
#print axioms Conway99.tendsto_theta_one
#print axioms Conway99.theta_split
#print axioms Conway99.theta_modular
#print axioms Conway99.gauss_sum_even
#print axioms Conway99.gauss_sum_even_eq
#print axioms Conway99.card_graphPrisms_le
#print axioms Conway99.card_cliquePairs_three_le
#print axioms Conway99.card_cliquePairs_two_ge
#print axioms Conway99.card_DQ
#print axioms Conway99.phiQ_mk
#print axioms Conway99.sum_eq_sum_good
#print axioms Conway99.gauss_sub
#print axioms Conway99.gauss_diagonal
#print axioms Conway99.exists_diag
#print axioms Conway99.milgram
#print axioms Conway99.exists_isotropic_three
#print axioms Conway99.descent_step
#print axioms Conway99.exists_isotropic_vector
#print axioms Conway99.gauss_of_det_seven
#print axioms Conway99.exists_det_49
#print axioms Conway99.finrank_adj_eigenspace
#print axioms Conway99.exists_dual
#print axioms Conway99.rank_eq
#print axioms Conway99.rannou_det_49
#print axioms Conway99.overlattice_dual
#print axioms Conway99.rannou_det_49_dual
#print axioms Conway99.trace_zero_of_cube
#print axioms Conway99.odd_root_false
#print axioms Conway99.odd_eigenvector_norm
#print axioms Conway99.SignedData.finrank_eigenspace
#print axioms Conway99.sum_sq_pair
#print axioms Conway99.tripleVector_grid
#print axioms Conway99.RootTriple.norm
#print axioms Conway99.RootTriple.orthogonal
#print axioms Conway99.no_four_root_triples
#print axioms Conway99.graph_rannou_det_49
#print axioms Conway99.graph_odd_eigenvector_norm
#print axioms Conway99.SignedData.sum_mod_eight
#print axioms Conway99.InvolutionData.signed_sum_mod
#print axioms Conway99.exists_signedData_mod_eight
#print axioms Conway99.form_descent_step
#print axioms Conway99.form_isotropic_vector
#print axioms Conway99.SevenForm.natAbs_det
#print axioms Conway99.even_neighbor
#print axioms Conway99.OddSevenData.det_cases
#print axioms Conway99.OddSevenData.descent
#print axioms Conway99.OddSevenData.anisotropic
#print axioms Conway99.OddSevenData.no_unimodular
#print axioms Conway99.SignedData.oddSevenData
#print axioms Conway99.SignedData.rank_signedH
#print axioms Conway99.SignedData.lattice
#print axioms Conway99.form_nonneg_of_mul_self
#print axioms Conway99.srg_shifted_mul_self
#print axioms Conway99.srg_form_nonneg
#print axioms Conway99.form_neg_four_nonneg
#print axioms Conway99.form_three_nonneg
#print axioms Conway99.sum_sq_add_sub
#print axioms Conway99.sum_sq_prism_far
#print axioms Conway99.sum_sq_two_pairs
#print axioms Conway99.sum_sq_far_pairs
#print axioms Conway99.tripleVector_dvd
#print axioms Conway99.far_prisms_eq
#print axioms Conway99.far_prisms_neighbors
#print axioms Conway99.star_edges

#print axioms Conway99.Correspondence.edge_kernel_bound
#print axioms Conway99.Correspondence.mixed_dimension
#print axioms Conway99.Correspondence.signs_dimension
#print axioms Conway99.Correspondence.dimension_sum
#print axioms Conway99.Correspondence.square_dimension
#print axioms Conway99.Correspondence.primitive_dimension
#print axioms Conway99.Correspondence.rooted_dimension
#print axioms Conway99.Correspondence.rooted_witness
#print axioms Conway99.Correspondence.centered_lift
#print axioms Conway99.Correspondence.lift_remainder
#print axioms Conway99.Correspondence.cyclic_perpendicular
#print axioms Conway99.Correspondence.cyclic_zero
#print axioms Conway99.Correspondence.liftable_iff
#print axioms Conway99.Correspondence.lift_rank
#print axioms Conway99.Correspondence.lift_codimension
#print axioms Conway99.Correspondence.no_edge_lift
#print axioms Conway99.Correspondence.residual_dimension
#print axioms Conway99.Correspondence.residual_edge
#print axioms Conway99.Correspondence.residual_equal
#print axioms Conway99.Correspondence.balanced_dimension
#print axioms Conway99.Correspondence.local_dimensions
#print axioms Conway99.Correspondence.residual_columns
#print axioms Conway99.Correspondence.balanced_witness
#print axioms Conway99.Correspondence.primitive_negative
#print axioms Conway99.Correspondence.skew_commuting_zero
#print axioms Conway99.Correspondence.boundary_kernel
#print axioms Conway99.Correspondence.boundary_rank
#print axioms Conway99.Correspondence.balanced_edge_bound
#print axioms Conway99.Correspondence.contact_trace
#print axioms Conway99.Correspondence.contact_boundary
#print axioms Conway99.Correspondence.reduced_trace
#print axioms Conway99.Correspondence.balanced_reduced
#print axioms Conway99.Correspondence.reduced_rank
#print axioms Conway99.Correspondence.reduced_energy
#print axioms Conway99.Correspondence.contact_rank
#print axioms Conway99.Correspondence.balanced_contact_bound
#print axioms Conway99.Correspondence.turns_dimension
#print axioms Conway99.Correspondence.section_right
#print axioms Conway99.Correspondence.square_outputs
#print axioms Conway99.Correspondence.primitive_exact
#print axioms Conway99.Correspondence.residual_condition
#print axioms Conway99.Correspondence.residual_exact
#print axioms Conway99.Correspondence.square_lower
#print axioms Conway99.Correspondence.square_excess
#print axioms Conway99.Correspondence.square_upper
#print axioms Conway99.Correspondence.square_threshold
#print axioms Conway99.Correspondence.excess_threshold
#print axioms Conway99.Correspondence.flux_cube
#print axioms Conway99.Correspondence.contact_first
#print axioms Conway99.Correspondence.contact_cube
#print axioms Conway99.Correspondence.reduced_first
#print axioms Conway99.Correspondence.reduced_cube
#print axioms Conway99.Correspondence.cubic_trace_bound
#print axioms Conway99.Correspondence.cubic_rank
#print axioms Conway99.Correspondence.cubic_silent
#print axioms Conway99.Correspondence.balanced_cubic_bound
#print axioms Conway99.Correspondence.square_cubic_bound
#print axioms Conway99.Correspondence.fourth_energy
#print axioms Conway99.Correspondence.fourth_trace_of_loss
#print axioms Conway99.Correspondence.quartic_rank_test
#print axioms Conway99.Correspondence.rank_of_overlap
#print axioms Conway99.Correspondence.reflected_overlap
#print axioms Conway99.Correspondence.contact_loss
#print axioms Conway99.Correspondence.fourth_trace
#print axioms Conway99.Correspondence.fourth_rank
#print axioms Conway99.Correspondence.rank_comparison
#print axioms Conway99.Correspondence.fourth_bounds
#print axioms Conway99.Correspondence.fourth_spread
#print axioms Conway99.Correspondence.fourth_loss_ceiling
#print axioms Conway99.Correspondence.quartic_test_ceiling
#print axioms Conway99.Correspondence.turn_budget
#print axioms Conway99.Correspondence.third_energy
#print axioms Conway99.Correspondence.turned_energy
#print axioms Conway99.Correspondence.turned_kernel_test
#print axioms Conway99.Correspondence.turned_kernel
#print axioms Conway99.Correspondence.turned_bounds
#print axioms Conway99.Correspondence.turned_primitive
#print axioms Conway99.Correspondence.square_matches
#print axioms Conway99.Correspondence.double_mixed
#print axioms Conway99.Correspondence.double_energy
#print axioms Conway99.Correspondence.double_trace
#print axioms Conway99.Correspondence.double_moment
#print axioms Conway99.Correspondence.double_potential_bound
#print axioms Conway99.Correspondence.negative_dimension
#print axioms Conway99.Correspondence.double_negative_trace
#print axioms Conway99.Correspondence.adjusted_kernel
#print axioms Conway99.Correspondence.adjusted_rank
#print axioms Conway99.Correspondence.adjusted_trace
#print axioms Conway99.Correspondence.adjusted_second
#print axioms Conway99.Correspondence.double_rank
#print axioms Conway99.Correspondence.double_upper
#print axioms Conway99.Correspondence.double_bounds
#print axioms Conway99.Correspondence.double_threshold
#print axioms Conway99.Correspondence.contact_energy_limit
#print axioms Conway99.Correspondence.contact_moment_limit
#print axioms Conway99.Correspondence.moment_spread
#print axioms Conway99.Correspondence.loss_budget
#print axioms Conway99.Correspondence.quartic_limit
#print axioms Conway99.Correspondence.variable_limit
#print axioms Conway99.Correspondence.scaled_rank_test
#print axioms Conway99.Correspondence.scaled_limit
#print axioms Conway99.Correspondence.rank_thresholds
#print axioms Conway99.Correspondence.lower_window
#print axioms Conway99.Correspondence.upper_window
#print axioms Conway99.Correspondence.period_window
#print axioms Conway99.Correspondence.distant_weight
#print axioms Conway99.Correspondence.distant_local
#print axioms Conway99.Correspondence.joint_exclusive
#print axioms Conway99.Correspondence.distant_mass
#print axioms Conway99.Correspondence.distant_projection
#print axioms Conway99.Correspondence.distant_loss
#print axioms Conway99.Correspondence.distant_rank
#print axioms Conway99.Correspondence.distant_upper
#print axioms Conway99.Correspondence.shift_overlap
#print axioms Conway99.Correspondence.contact_overlap
#print axioms Conway99.Correspondence.joint_energy
#print axioms Conway99.Correspondence.joint_trace
#print axioms Conway99.Correspondence.square_rank_test
#print axioms Conway99.Correspondence.joint_rank
#print axioms Conway99.Correspondence.joint_rank_test
#print axioms Conway99.Correspondence.joint_upper
#print axioms Conway99.Correspondence.slope_square
#print axioms Conway99.Correspondence.slope_correlation
#print axioms Conway99.Correspondence.slope_bound
#print axioms Conway99.Correspondence.slope_rayleigh
#print axioms Conway99.Correspondence.slope_trace
#print axioms Conway99.Correspondence.slope_upper
#print axioms Conway99.Correspondence.rank_equations
#print axioms Conway99.Correspondence.rank_avoidance
#print axioms Conway99.Correspondence.rank_forced
#print axioms Conway99.Correspondence.pencil_dimension
#print axioms Conway99.Correspondence.forced_rank
#print axioms Conway99.Correspondence.primitive_rank_test
#print axioms Conway99.Correspondence.exclusion_suffices
#print axioms Conway99.Correspondence.forced_equations
#print axioms Conway99.Correspondence.direction_triangle
#print axioms Conway99.Correspondence.direction_swap
#print axioms Conway99.Correspondence.direction_rank
#print axioms Conway99.Correspondence.rest_column
#print axioms Conway99.Correspondence.edge_rest_bounds
#print axioms Conway99.Correspondence.edge_recovery_test
#print axioms Conway99.Correspondence.edge_values_rank
#print axioms Conway99.Correspondence.silence_bounds
#print axioms Conway99.Correspondence.silence_support
#print axioms Conway99.Correspondence.parallel_modes
#print axioms Conway99.Correspondence.rotate_column
#print axioms Conway99.Correspondence.class_neighbors
#print axioms Conway99.Correspondence.column_dimension
#print axioms Conway99.Correspondence.full_column_rank
#print axioms Conway99.Correspondence.class_identity
#print axioms Conway99.Correspondence.column_class_bounds
#print axioms Conway99.Correspondence.column_block
#print axioms Conway99.Correspondence.column_witness
#print axioms Conway99.Correspondence.column_generation_test
#print axioms Conway99.Correspondence.pair_card
#print axioms Conway99.Correspondence.zero_pair_iff
#print axioms Conway99.Correspondence.second_column_rank
#print axioms Conway99.Correspondence.link_count
#print axioms Conway99.Correspondence.pair_incidence
#print axioms Conway99.Correspondence.turn_disjoint
#print axioms Conway99.Correspondence.capacity_rank
#print axioms Conway99.Correspondence.pair_move_rank
#print axioms Conway99.Correspondence.pair_class_identity
#print axioms Conway99.Correspondence.pair_class_bounds
#print axioms Conway99.Correspondence.pair_witness
#print axioms Conway99.Correspondence.pair_generation_test
#print axioms Conway99.Correspondence.observation_identity
#print axioms Conway99.Correspondence.observation_budget
#print axioms Conway99.Correspondence.observation_floor
#print axioms Conway99.Correspondence.observation_threshold
#print axioms Conway99.Correspondence.pair_threshold
#print axioms Conway99.Correspondence.rank_threshold
#print axioms Conway99.Correspondence.reconstruction_failure
#print axioms Conway99.Correspondence.rigidity_iff_nonexistence
#print axioms Conway99.Correspondence.balanced_edges_rank
#print axioms Conway99.Correspondence.quiet_iff
#print axioms Conway99.Correspondence.quiet_periods_le
#print axioms Conway99.Correspondence.period_split
#print axioms Conway99.Correspondence.quiet_square_bound
#print axioms Conway99.Correspondence.quiet_grid_bound
#print axioms Conway99.Correspondence.unseen_bound
#print axioms Conway99.Correspondence.column_ceiling
#print axioms Conway99.Correspondence.one_column_ceiling
#print axioms Conway99.Correspondence.joint_count
#print axioms Conway99.Correspondence.contact_count
#print axioms Conway99.Correspondence.positive_layer_trace
#print axioms Conway99.Correspondence.negative_layer_trace
#print axioms Conway99.Correspondence.layer_rank_test
#print axioms Conway99.Correspondence.layer_ceiling
#print axioms Conway99.Correspondence.star_square_lower
#print axioms Conway99.Correspondence.star_bound
#print axioms Conway99.Correspondence.star_ceiling
#print axioms Conway99.Correspondence.no_ten
#print axioms Conway99.Correspondence.Coincidence.chain
#print axioms Conway99.Correspondence.met_total
#print axioms Conway99.Correspondence.tip_density
#print axioms Conway99.Correspondence.moment_density
#print axioms Conway99.Correspondence.joint_density
#print axioms Conway99.Correspondence.layer_rank_general
#print axioms Conway99.Correspondence.coincidence_ceiling
#print axioms Conway99.Correspondence.edge_square
#print axioms Conway99.Correspondence.full_rank_test
#print axioms Conway99.Correspondence.edge_ceiling
#print axioms Conway99.Correspondence.met_prisms
#print axioms Conway99.Correspondence.moment_cubes
#print axioms Conway99.Correspondence.cube_ceiling
#print axioms Conway99.Correspondence.edge_star
#print axioms Conway99.Correspondence.hub_ceiling
#print axioms Conway99.Correspondence.outer_budget
#print axioms Conway99.Correspondence.degree_budget
#print axioms Conway99.Correspondence.met_flat
#print axioms Conway99.Correspondence.moment_limit
#print axioms Conway99.Correspondence.run_ceiling
#print axioms Conway99.Correspondence.met_third
#print axioms Conway99.Correspondence.link_ceiling
#print axioms Conway99.Correspondence.Coincidence.own_skew
#print axioms Conway99.Correspondence.skew_total
#print axioms Conway99.Correspondence.flat_breaks
#print axioms Conway99.Correspondence.moment_skew
#print axioms Conway99.Correspondence.skew_ceiling
#print axioms Conway99.Correspondence.skew_waste
#print axioms Conway99.Correspondence.Coincidence.capped_own
#print axioms Conway99.Correspondence.capped_total
#print axioms Conway99.Correspondence.moment_capped
#print axioms Conway99.Correspondence.cap_ceiling
#print axioms Conway99.Correspondence.Coincidence.double_skew
#print axioms Conway99.Correspondence.four_corners
#print axioms Conway99.Correspondence.fork_total
#print axioms Conway99.Correspondence.flat_gaps
#print axioms Conway99.Correspondence.own_flats
#print axioms Conway99.Correspondence.skew_gaps
#print axioms Conway99.Correspondence.fork_ceiling
#print axioms Conway99.Correspondence.mark_form
#print axioms Conway99.Correspondence.star_square_sharp
#print axioms Conway99.Correspondence.sharp_star
#print axioms Conway99.Correspondence.thin_sharp
#print axioms Conway99.Correspondence.skew_prisms
#print axioms Conway99.Correspondence.full_pair
#print axioms Conway99.Correspondence.run_total
#print axioms Conway99.Correspondence.flat_sole
#print axioms Conway99.Correspondence.flat_wide
#print axioms Conway99.Correspondence.gap_ceiling
#print axioms Conway99.Correspondence.gap_bounds
#print axioms Conway99.Correspondence.period_ceiling
#print axioms Conway99.Correspondence.diagonal_ceiling
#print axioms Conway99.Correspondence.diagonal_bounds
#print axioms Conway99.Correspondence.diagonal_periods
#print axioms Conway99.Correspondence.mixed_test
#print axioms Conway99.Correspondence.mixed_form_off
#print axioms Conway99.Correspondence.face_pairs
#print axioms Conway99.Correspondence.face_tips
#print axioms Conway99.Correspondence.tip_pairs
#print axioms Conway99.Correspondence.tip_adjacent
#print axioms Conway99.Correspondence.hex_total
#print axioms Conway99.Correspondence.tip_total_square
#print axioms Conway99.Correspondence.square_faces
#print axioms Conway99.Correspondence.square_tips
#print axioms Conway99.Correspondence.square_pairs
#print axioms Conway99.Correspondence.cubes_capped
#print axioms Conway99.Correspondence.cap_budget
#print axioms Conway99.Correspondence.tip_ceiling
#print axioms Conway99.Correspondence.tip_ceiling_bounds
#print axioms Conway99.Correspondence.tip_ceiling_periods
#print axioms Conway99.Correspondence.diagonal_gap_nonneg
#print axioms Conway99.Correspondence.apex_bound
#print axioms Conway99.Correspondence.apex_row
#print axioms Conway99.Correspondence.square_tips_gap
#print axioms Conway99.Correspondence.cube_budget
#print axioms Conway99.Correspondence.weighted_ceiling
#print axioms Conway99.Correspondence.weighted_step_fold
#print axioms Conway99.Correspondence.weighted_mixed_fold
#print axioms Conway99.Correspondence.step_fold
#print axioms Conway99.Correspondence.mixed_fold
#print axioms Conway99.Correspondence.weighted_bent_test
#print axioms Conway99.Correspondence.joint_cube_bound
#print axioms Conway99.Correspondence.joint_endpoint
#print axioms Conway99.Correspondence.joint_ceiling
#print axioms Conway99.Correspondence.joint_cube_ceiling
#print axioms Conway99.Correspondence.endpoint_trace
#print axioms Conway99.Correspondence.bend_coincidences
#print axioms Conway99.Correspondence.bend_prisms
#print axioms Conway99.Correspondence.eight_obstruction
#print axioms Conway99.Correspondence.lower_endpoint
#print axioms Conway99.Correspondence.bent_seven
#print axioms Conway99.Correspondence.bent_six
#print axioms Conway99.Correspondence.prism_interval
#print axioms Conway99.Correspondence.mixed_frame_dual
#print axioms Conway99.Correspondence.mixed_gram_residual
#print axioms Conway99.Correspondence.mixed_family_residual
#print axioms Conway99.Correspondence.mixed_residual
#print axioms Conway99.Correspondence.mixed_gram
#print axioms Conway99.Correspondence.mixed_family
#print axioms Conway99.Correspondence.weighted_residual
#print axioms Conway99.Correspondence.mixed_barrier
#print axioms Conway99.Correspondence.bent_barrier
#print axioms Conway99.Correspondence.joint_barrier
#print axioms Conway99.Correspondence.tip_fourth_pos
#print axioms Conway99.Correspondence.tip_residual
#print axioms Conway99.Correspondence.residual_ceiling
#print axioms Conway99.Correspondence.residual_target
#print axioms Conway99.Correspondence.residual_endpoint
#print axioms Conway99.Correspondence.frame_credit_zero
#print axioms Conway99.Correspondence.frame_fit
#print axioms Conway99.Correspondence.tip_credit
#print axioms Conway99.Correspondence.subspace_error
#print axioms Conway99.Correspondence.mark_subspace
#print axioms Conway99.Correspondence.mark_endpoint
#print axioms Conway99.Correspondence.mark_target
#print axioms Conway99.Correspondence.prism_weights
#print axioms Conway99.Correspondence.uncovered_flats
#print axioms Conway99.Correspondence.uncovered_meetings
#print axioms Conway99.Correspondence.prism_data
#print axioms Conway99.Correspondence.PrismData.upper
#print axioms Conway99.Correspondence.PrismData.edge
#print axioms Conway99.Correspondence.grid_allowance_iff
#print axioms Conway99.Correspondence.PrismData.profile
#print axioms Conway99.Correspondence.prism_edge
#print axioms Conway99.Correspondence.prism_profile
#print axioms Conway99.Correspondence.prism_window
#print axioms Conway99.Correspondence.heavy_prisms
#print axioms Conway99.Correspondence.PrismWeights.reduce
#print axioms Conway99.Correspondence.PrismWeights.interpolate
#print axioms Conway99.Correspondence.PrismSupport.free
#print axioms Conway99.Correspondence.PrismSupport.top
#print axioms Conway99.Correspondence.PrismSupport.join
#print axioms Conway99.Correspondence.PrismSupport.low
#print axioms Conway99.Correspondence.PrismSupport.base
#print axioms Conway99.Correspondence.PrismSupport.small
#print axioms Conway99.Correspondence.PrismSupport.high
#print axioms Conway99.Correspondence.PrismSupport.cap
#print axioms Conway99.Correspondence.prism_projection
#print axioms Conway99.Correspondence.prism_inverse
#print axioms Conway99.Correspondence.prism_ranks
#print axioms Conway99.Correspondence.crossing_window
#print axioms Conway99.Correspondence.prism_plateau
#print axioms Conway99.Correspondence.prism_rectangle
#print axioms Conway99.Correspondence.basic_test_rank
#print axioms Conway99.Correspondence.grid_rank_cap
#print axioms Conway99.Correspondence.grid_decomposition
#print axioms Conway99.Correspondence.prism_grid_ranks
#print axioms Conway99.Correspondence.prism_remainder
#print axioms Conway99.Correspondence.crossing_rank
#print axioms Conway99.Correspondence.prism_improvement
#print axioms Conway99.Correspondence.meetings_four
#print axioms Conway99.Correspondence.cube_mass_eight
#print axioms Conway99.Correspondence.cube_dual
#print axioms Conway99.Correspondence.side_induced
#print axioms Conway99.Correspondence.cube_mass_partitions
#print axioms Conway99.Correspondence.cube_mass_supports
#print axioms Conway99.Correspondence.cube_support_iff
#print axioms Conway99.Correspondence.endpoint_cubes
#print axioms Conway99.Correspondence.cube_budget_parity
#print axioms Conway99.Correspondence.endpoint_prisms
#print axioms Conway99.Correspondence.endpoint_exclusion
#print axioms Conway99.Correspondence.hex_uncovered
#print axioms Conway99.Correspondence.uncovered_ceiling
#print axioms Conway99.Correspondence.upper_prisms
#print axioms Conway99.Correspondence.cube_support_budget
#print axioms Conway99.Correspondence.cube_support_bound
#print axioms Conway99.Correspondence.separated_cubes
#print axioms Conway99.Correspondence.cube_spacing_bound
#print axioms Conway99.Correspondence.endpoint_supports
#print axioms Conway99.Correspondence.endpoint_spacing
#print axioms Conway99.Correspondence.period_edge_iff
#print axioms Conway99.Correspondence.edge_penalty_iff
#print axioms Conway99.Correspondence.square_algebra_action
#print axioms Conway99.Correspondence.period_pair_vanish
#print axioms Conway99.Correspondence.face_adj_square
#print axioms Conway99.Correspondence.face_j_rows
#print axioms Conway99.Correspondence.face_j_diag
#print axioms Conway99.Correspondence.face_two_law
#print axioms Conway99.Correspondence.face_sum_law
#print axioms Conway99.Correspondence.face_shift_iff
#print axioms Conway99.Correspondence.face_perimeter_closed
#print axioms Conway99.Correspondence.face_diff_adj
#print axioms Conway99.Correspondence.face_obstruction
#print axioms Conway99.Correspondence.face_node_adj
#print axioms Conway99.Correspondence.face_cross_adj
#print axioms Conway99.Correspondence.face_sandwich_adj
#print axioms Conway99.Correspondence.face_lift_commute
#print axioms Conway99.Correspondence.face_far_congr
#print axioms Conway99.Correspondence.face_operator_twice
#print axioms Conway99.Correspondence.face_triangle_set
#print axioms Conway99.Correspondence.face_square_set
#print axioms Conway99.Correspondence.face_lift_value
#print axioms Conway99.Correspondence.face_lift_off
#print axioms Conway99.Correspondence.face_lift_entries
#print axioms Conway99.Correspondence.face_gradient_iff
#print axioms Conway99.Correspondence.face_perimeter_value
#print axioms Conway99.Correspondence.face_perimeter_diag
#print axioms Conway99.Correspondence.face_complex
#print axioms Conway99.Correspondence.face_binary
#print axioms Conway99.Correspondence.binary_input_iff
#print axioms Conway99.Correspondence.binary_output_iff
#print axioms Conway99.Correspondence.binary_input_zero
#print axioms Conway99.Correspondence.binary_input_anti
#print axioms Conway99.Correspondence.binary_read_even
#print axioms Conway99.Correspondence.binary_fst_kernel
#print axioms Conway99.Correspondence.binary_snd_kernel
#print axioms Conway99.Correspondence.binary_defect
#print axioms Conway99.Correspondence.binary_stable
#print axioms Conway99.Correspondence.binary_dimension
#print axioms Conway99.Correspondence.square_error_iff
#print axioms Conway99.Correspondence.square_error_cast
#print axioms Conway99.Correspondence.square_reduction_iff
#print axioms Conway99.Correspondence.square_reduction_parity
#print axioms Conway99.Correspondence.square_equations_zero
#print axioms Conway99.Correspondence.square_reduction_integral
#print axioms Conway99.Correspondence.period_lift_formula
#print axioms Conway99.Correspondence.period_stable_iff
#print axioms Conway99.Correspondence.period_four_iff
#print axioms Conway99.Correspondence.edge_error_iff
#print axioms Conway99.Correspondence.edge_error_cast
#print axioms Conway99.Correspondence.edge_reduction_binary
#print axioms Conway99.Correspondence.edge_equations_zero
#print axioms Conway99.Correspondence.edge_reduction_integral
#print axioms Conway99.Correspondence.period_two_losses
#print axioms Conway99.Correspondence.period_rank_test
#print axioms Conway99.Correspondence.period_joint_test
#print axioms Conway99.Correspondence.face_row_vec
#print axioms Conway99.Correspondence.face_row_sum
#print axioms Conway99.Correspondence.face_adj_one
#print axioms Conway99.Correspondence.face_row_condition
#print axioms Conway99.Correspondence.face_lift_balance
#print axioms Conway99.Correspondence.face_edge_rows
#print axioms Conway99.Correspondence.face_perimeter_rows
#print axioms Conway99.Correspondence.face_balance_section
#print axioms Conway99.Correspondence.face_row_range
#print axioms Conway99.Correspondence.face_row_rank
#print axioms Conway99.Correspondence.face_centered_rank
#print axioms Conway99.Correspondence.face_residue_anti
#print axioms Conway99.Correspondence.face_equal_commute
#print axioms Conway99.Correspondence.face_residue_centered
#print axioms Conway99.Correspondence.face_integral_iff
#print axioms Conway99.Correspondence.face_residue_integral
#print axioms Conway99.Correspondence.face_residue_losses
#print axioms Conway99.Correspondence.face_top_cast
#print axioms Conway99.Correspondence.face_top_injective
#print axioms Conway99.Correspondence.face_top_preimage
#print axioms Conway99.Correspondence.face_equal_total
#print axioms Conway99.Correspondence.face_equal_sum
#print axioms Conway99.Correspondence.face_constant
#print axioms Conway99.Correspondence.face_row_differences
#print axioms Conway99.Correspondence.face_top_section
#print axioms Conway99.Correspondence.face_top_split
#print axioms Conway99.Correspondence.face_rows_power
#print axioms Conway99.Correspondence.face_four_centered
#print axioms Conway99.PairMoment.near_value
#print axioms Conway99.PairMoment.near_closed
#print axioms Conway99.PairMoment.marks
#print axioms Conway99.PairMoment.meet
#print axioms Conway99.PairMoment.near_dot
#print axioms Conway99.PairMoment.near_square
#print axioms Conway99.PairMoment.surround_dot
#print axioms Conway99.PairMoment.trim_dot
#print axioms Conway99.PairMoment.square_column
#print axioms Conway99.PairMoment.gram_sum
#print axioms Conway99.PairMoment.joining
#print axioms Conway99.PairMoment.separated_square
#print axioms Conway99.PairMoment.entry_square
#print axioms Conway99.PairMoment.total_prism
#print axioms Conway99.PairMoment.complete_square
#print axioms Conway99.PairMoment.pair_moment
#print axioms Conway99.PairMoment.diagonal_incidence
#print axioms Conway99.PairMoment.incidence_gram
#print axioms Conway99.PairMoment.incidence_moment
#print axioms Conway99.ComplementMoment.complement_weight
#print axioms Conway99.ComplementMoment.near_total
#print axioms Conway99.ComplementMoment.complement_entry
#print axioms Conway99.ComplementMoment.mass_total
#print axioms Conway99.ComplementMoment.disjoint_moment
#print axioms Conway99.ComplementMoment.joint_entry
#print axioms Conway99.ComplementMoment.joint_row
#print axioms Conway99.ComplementMoment.joint_square
#print axioms Conway99.ComplementMoment.joint_moment
#print axioms Conway99.ComplementMoment.complement_moment
#print axioms Conway99.ComplementMoment.nonedge_gram
#print axioms Conway99.ComplementMoment.nonedge_moment
#print axioms Conway99.ComplementMoment.nonedge_values
#print axioms Conway99.ComplementMoment.nonedge_joint
#print axioms Conway99.VertexMoment.overlap
#print axioms Conway99.VertexMoment.contacts
#print axioms Conway99.VertexMoment.factor
#print axioms Conway99.VertexMoment.disjoint_contacts
#print axioms Conway99.VertexMoment.weighted_entries
#print axioms Conway99.VertexMoment.vertex_totals
#print axioms Conway99.VertexMoment.vertex_trace
#print axioms Conway99.VertexMoment.vertex_adjacency
#print axioms Conway99.Correspondence.ternarySquare
#print axioms Conway99.Correspondence.ternary_square_at
#print axioms Conway99.Correspondence.ternary_square_edge
#print axioms Conway99.Correspondence.ternary_square_value
#print axioms Conway99.Correspondence.ternary_square_neighbor
#print axioms Conway99.Correspondence.ternary_square_entries
#print axioms Conway99.Correspondence.ternary_square_equation
#print axioms Conway99.Correspondence.ternary_square_lift
#print axioms Conway99.Correspondence.ternary_square_radical
#print axioms Conway99.Correspondence.ternary_edge_transport
#print axioms Conway99.Correspondence.ternary_shift_constant
#print axioms Conway99.Correspondence.ternary_label_constant
#print axioms Conway99.Correspondence.ternary_square_kernel
#print axioms Conway99.Correspondence.ternary_square_injective
#print axioms Conway99.Correspondence.ternarySquareMap
#print axioms Conway99.Correspondence.ternary_square_image
#print axioms Conway99.Correspondence.ternary_square_rank
#print axioms Conway99.Correspondence.ternary_square_split
#print axioms Conway99.Correspondence.ternary_square_gradient
#print axioms Conway99.Correspondence.ternary_square_recovery
#print axioms Conway99.Correspondence.ternary_square_projector
#print axioms Conway99.Correspondence.ternaryDiagonal
#print axioms Conway99.Correspondence.ternary_diagonal_value
#print axioms Conway99.Correspondence.ternary_point_load
#print axioms Conway99.Correspondence.ternary_diagonal_decomposition
#print axioms Conway99.Correspondence.ternary_square_defect
#print axioms Conway99.Correspondence.ternary_face_defect
#print axioms Conway99.Correspondence.ternary_complement_bridge
#print axioms Conway99.Correspondence.ternary_moment_bridge
#print axioms Conway99.Correspondence.ternary_diagonal_rows
#print axioms Conway99.Correspondence.ternary_mixed_plane
#print axioms Conway99.Correspondence.ternary_complement_iff
#print axioms Conway99.Correspondence.ternary_complement_rank
#print axioms Conway99.Correspondence.ternary_mixed_inverse
#print axioms Conway99.Correspondence.ternary_far_difference
#print axioms Conway99.Correspondence.ternary_recovery
#print axioms Conway99.Correspondence.ternary_transport_value
#print axioms Conway99.Correspondence.ternary_transport_edge
#print axioms Conway99.Correspondence.ternary_transport_neighbor
#print axioms Conway99.Correspondence.ternary_transport_form
#print axioms Conway99.Correspondence.ternary_transport_left
#print axioms Conway99.Correspondence.ternary_transport_entries
#print axioms Conway99.Correspondence.ternary_transport
#print axioms Conway99.Correspondence.ternary_commuting
#print axioms Conway99.Correspondence.ternary_gradient
#print axioms Conway99.Correspondence.signed_gradient_closed
#print axioms Conway99.Correspondence.signed_gradient_constant
#print axioms Conway99.Correspondence.signed_gradient_square
#print axioms Conway99.Correspondence.signed_gradient_difference
#print axioms Conway99.Correspondence.signed_gradient_potential
#print axioms Conway99.Correspondence.signed_gradient_annihilator
#print axioms Conway99.Correspondence.signed_lift_commute
#print axioms Conway99.Correspondence.signed_lift_entry
#print axioms Conway99.Correspondence.signed_lift_scaled
#print axioms Conway99.Correspondence.signed_exponent
#print axioms Conway99.Correspondence.sign_fixed_bound
#print axioms Conway99.Correspondence.sign_scalar_bound
#print axioms Conway99.Correspondence.sign_not_scalar
#print axioms Conway99.Correspondence.jaegerSchur
#print axioms Conway99.Correspondence.jaegerOver
#print axioms Conway99.Correspondence.jaegerAlgebra
#print axioms Conway99.Correspondence.jaegerCast
#print axioms Conway99.Correspondence.jaeger_scalar_over
#print axioms Conway99.Correspondence.jaeger_scalar
#print axioms Conway99.Correspondence.jaeger_sign_separation
#print axioms Conway99.Correspondence.jaeger_exchange_separation
#print axioms Conway99.Correspondence.sign_not_jaeger
#print axioms Conway99.Correspondence.exchange_not_jaeger
#print axioms Conway99.Correspondence.jaeger_sign_separation_over
#print axioms Conway99.Correspondence.jaeger_exchange_separation_over
#print axioms Conway99.Correspondence.orderedCoefficients
#print axioms Conway99.Correspondence.squareWord
#print axioms Conway99.Correspondence.squareReverse
#print axioms Conway99.Correspondence.squareOpposite
#print axioms Conway99.Correspondence.square_words
#print axioms Conway99.Correspondence.square_opposite_value
#print axioms Conway99.Correspondence.square_opposite_entry
#print axioms Conway99.Correspondence.square_schur_product
#print axioms Conway99.Correspondence.square_schur_projection
#print axioms Conway99.Correspondence.square_schur_transpose
#print axioms Conway99.Correspondence.square_schur_closure
#print axioms Conway99.PairTable.reversal
#print axioms Conway99.PairTable.no_invariant
#print axioms Conway99.PairTable.preserves_kernel
#print axioms Conway99.PairTable.difference_mem
#print axioms Conway99.PairTable.no_products
#print axioms Conway99.PairTable.direct_bridge
#print axioms Conway99.PairTable.unit_apply
#print axioms Conway99.PairTable.masks_universal
#print axioms Conway99.FoldedTable.card_label
#print axioms Conway99.FoldedTable.color_onto
#print axioms Conway99.FoldedTable.color_act
#print axioms Conway99.FoldedTable.orbit
#print axioms Conway99.FoldedTable.rep_color
#print axioms Conway99.FoldedTable.cylinders
#print axioms Conway99.FoldedTable.identity_color
#print axioms Conway99.FoldedTable.edge_color
#print axioms Conway99.FoldedTable.diagonal
#print axioms Conway99.FoldedTable.folded_table
#print axioms Conway99.Correspondence.equal_dimension
#print axioms Conway99.Correspondence.quiet_ceiling
#print axioms Conway99.Correspondence.equations_ceiling
#print axioms Conway99.Correspondence.rank_ceiling
#print axioms Conway99.Correspondence.middle_rank_test
#print axioms Conway99.Correspondence.lower_rank_test
#print axioms Conway99.Correspondence.forced_middle_rank
#print axioms Conway99.Correspondence.spread_dimension
#print axioms Conway99.Correspondence.spread_shares
#print axioms Conway99.Correspondence.spread_ceiling
#print axioms Conway99.Correspondence.spread_threshold
#print axioms Conway99.Correspondence.remainder_binary
#print axioms Conway99.Correspondence.binary_ceiling
#print axioms Conway99.Correspondence.adjacency_alternating
#print axioms Conway99.Correspondence.idempotent_dimension
#print axioms Conway99.Correspondence.idempotent_ceiling
#print axioms Conway99.Correspondence.boundary_budget
#print axioms Conway99.Correspondence.commuting_bound
#print axioms Conway99.Correspondence.commuting_site
#print axioms Conway99.Correspondence.commuting_threshold
#print axioms Conway99.Correspondence.commuting_survivors
#print axioms Conway99.Correspondence.channel_reading
#print axioms Conway99.Correspondence.exterior_reading
#print axioms Conway99.Correspondence.pair_reflection
#print axioms Conway99.Correspondence.pair_recovery
#print axioms Conway99.Correspondence.commuting_integral
#print axioms Conway99.Correspondence.commuting_reduction
#print axioms Conway99.Correspondence.commuting_decreasing
#print axioms Conway99.Correspondence.commuting_binary
#print axioms Conway99.Correspondence.commuting_tests
#print axioms Conway99.Correspondence.commuting_pass
#print axioms Conway99.Correspondence.commuting_initial
#print axioms Conway99.Correspondence.commuting_squares
#print axioms Conway99.Correspondence.commuting_exterior_dimension
#print axioms Conway99.Correspondence.commuting_rank
#print axioms Conway99.Correspondence.commuting_rank_bound
#print axioms Conway99.Correspondence.commuting_rank_target
#print axioms Conway99.Correspondence.commuting_shared
#print axioms Conway99.Correspondence.commuting_column_cost
#print axioms Conway99.Correspondence.commuting_shortening
#print axioms Conway99.Correspondence.commuting_link
#print axioms Conway99.Correspondence.commuting_partner
#print axioms Conway99.Correspondence.commuting_link_target
#print axioms Conway99.Correspondence.commuting_link_survivors
#print axioms Conway99.Correspondence.commuting_short_variables
#print axioms Conway99.Correspondence.commuting_short_rank
#print axioms Conway99.Correspondence.commuting_short_target
#print axioms Conway99.Correspondence.binary_correction
#print axioms Conway99.Correspondence.binary_lift_bound
#print axioms Conway99.Correspondence.rootError_iff
#print axioms Conway99.Correspondence.RootPair.rational
#print axioms Conway99.Correspondence.commuting_saturation
#print axioms Conway99.Correspondence.commuting_stable
#print axioms Conway99.Correspondence.commuting_limit_iff
#print axioms Conway99.Correspondence.dividedRows_iff
#print axioms Conway99.Correspondence.dividedRows_mono
#print axioms Conway99.Correspondence.commuting_defect_step
#print axioms Conway99.Correspondence.commuting_defect_rank
#print axioms Conway99.Correspondence.commuting_defect_iff
#print axioms Conway99.Correspondence.commuting_defect_target
#print axioms Conway99.Correspondence.commuting_correction
#print axioms Conway99.Correspondence.commuting_errors_binary
#print axioms Conway99.Correspondence.commuting_strip_sums
#print axioms Conway99.Correspondence.commuting_mirror_rank
#print axioms Conway99.Correspondence.mirror_free
#print axioms Conway99.Correspondence.mirror_card
#print axioms Conway99.Correspondence.mirror_rank
#print axioms Conway99.Correspondence.mirror_eigen
#print axioms Conway99.Correspondence.mirror_support
#print axioms Conway99.Correspondence.mirror_pair_iff
#print axioms Conway99.Correspondence.mirror_pair_bound
#print axioms Conway99.Correspondence.mirror_survivors
#print axioms Conway99.Correspondence.mirror_target
#print axioms Conway99.Correspondence.farEigenspace_iff
#print axioms Conway99.Correspondence.mirror_independent
#print axioms Conway99.Correspondence.mirror_far_dimension
#print axioms Conway99.Correspondence.commuting_pulse_test
#print axioms Conway99.Correspondence.commuting_pulse_rank
#print axioms Conway99.Correspondence.commuting_pulse_target
#print axioms Conway99.Correspondence.set_edges
#print axioms Conway99.Correspondence.frame_sum
#print axioms Conway99.Correspondence.vertex_tally
#print axioms Conway99.Correspondence.coincidence_energy
#print axioms Conway99.Correspondence.coincidence_fold
#print axioms Conway99.Correspondence.bent_form
#print axioms Conway99.Correspondence.first_test
#print axioms Conway99.Correspondence.second_test
#print axioms Conway99.Correspondence.edge_eight
#print axioms Conway99.Correspondence.square_lower_eight
#print axioms Conway99.Correspondence.grid_square_eight
#print axioms Conway99.Petersen.petersen_weights
#print axioms Conway99.Correspondence.quad_rank_bound
#print axioms Conway99.Correspondence.quad_bound_ceiling
#print axioms Conway99.Correspondence.cubic_rank_bound
#print axioms Conway99.Correspondence.quartic_rank_bound
#print axioms Conway99.Correspondence.quintic_rank_bound
#print axioms Conway99.Correspondence.sextic_rank_bound
#print axioms Conway99.Correspondence.schur_rank_eq
#print axioms Conway99.Correspondence.schur_quad_bound
#print axioms Conway99.Correspondence.schur_cubic_bound
#print axioms Conway99.Correspondence.schur_quartic_bound
#print axioms Conway99.Correspondence.centeredSigns_dimension
#print axioms Conway99.Correspondence.squareOp_rank
#print axioms Conway99.Correspondence.centered_sandwich_square
#print axioms Conway99.Correspondence.centered_shift_square
#print axioms Conway99.Correspondence.edge_shift_opposed_zero
#print axioms Conway99.Correspondence.edge_shift_reflection
#print axioms Conway99.Correspondence.squareOp_quadratic_form
#print axioms Conway99.Correspondence.squareOp_quad_upper
#print axioms Conway99.Correspondence.squareOp_cubic_upper
#print axioms Conway99.Correspondence.squareOp_quartic_upper
#print axioms Conway99.Correspondence.thin_sandwich_diag
#print axioms Conway99.Correspondence.thin_sandwich_edge
#print axioms Conway99.Correspondence.thin_shift_energy
#print axioms Conway99.Correspondence.thin_sandwich_norm
#print axioms Conway99.Correspondence.thin_nonedge_norm
#print axioms Conway99.Correspondence.thin_sign_sandwich_bound
#print axioms Conway99.Correspondence.thin_operator_factorization
#print axioms Conway99.Correspondence.thinSpace_dimension
#print axioms Conway99.Correspondence.thinSource_energy
#print axioms Conway99.Correspondence.thinSource_energy_opposite
#print axioms Conway99.Correspondence.thinPositive_dim
#print axioms Conway99.Correspondence.thinSchur_rank
#print axioms Conway99.Correspondence.thinSchur_rank_le
#print axioms Conway99.Correspondence.thinSchur_quad_upper
#print axioms Conway99.Correspondence.thinSchur_cubic_upper
#print axioms Conway99.Correspondence.thinSchur_quartic_upper
#print axioms Conway99.Correspondence.thinSchur_quintic_upper
#print axioms Conway99.Correspondence.schur_target_617
#print axioms Conway99.Correspondence.cubic_target_493
#print axioms Conway99.Correspondence.quartic_target_426
#print axioms Conway99.Correspondence.quartic_target_394
#print axioms Conway99.Correspondence.degree2_thin_barrier
#print axioms Conway99.Correspondence.return_mass_prisms
#print axioms Conway99.Correspondence.thin_opposite_exact
#print axioms Conway99.Correspondence.thin_opposite_prisms
#print axioms Conway99.Correspondence.thin_opposite_window
#print axioms Conway99.Correspondence.thin_sandwich_energy
#print axioms Conway99.Correspondence.thin_frobenius_conservation
#print axioms Conway99.Correspondence.thin_gap_nonneg
#print axioms Conway99.Correspondence.thin_gap_kernel
#print axioms Conway99.Correspondence.thin_gap_rank
#print axioms Conway99.Correspondence.thin_gap_trace
#print axioms Conway99.Correspondence.untwisted_steps_energy
#print axioms Conway99.Correspondence.fold_fourth_mobius
#print axioms Conway99.Correspondence.mobius_edge_gap
#print axioms Conway99.Correspondence.square_lower_of_mobius_nine
#print axioms Conway99.Correspondence.square_lower_of_mobius_eight
#print axioms Conway99.Correspondence.square_lower_of_mobius_seven
#print axioms Conway99.Correspondence.square_lower_of_mobius_six
#print axioms Conway99.Correspondence.positive_dimension
#print axioms Conway99.Correspondence.shift_defect_kernel
#print axioms Conway99.Correspondence.shift_defect_rank
#print axioms Conway99.Correspondence.shift_defect_range
#print axioms Conway99.Correspondence.shift_defect_eq
#print axioms Conway99.Correspondence.shift_defect_trace
#print axioms Conway99.Correspondence.spectral_defect_move
#print axioms Conway99.Correspondence.spectral_defect_trace
#print axioms Conway99.Correspondence.spectral_defect_eq_proj
#print axioms Conway99.Correspondence.spectral_defect_bounds
#print axioms Conway99.Correspondence.spectral_defect_kernel
#print axioms Conway99.Correspondence.spectral_defect_rank
#print axioms Conway99.Correspondence.spectral_defect_range
#print axioms Conway99.Correspondence.range_rank_cap
#print axioms Conway99.Correspondence.square_lower_test
#print axioms Conway99.Correspondence.three_fifty_of_operator_cap
#print axioms Conway99.Correspondence.spectral_floor_lower
#print axioms Conway99.Correspondence.three_fifty_of_spectral_floor
#print axioms Conway99.Correspondence.shift_floor_lower
#print axioms Conway99.Correspondence.three_fifty_of_shift_floor
#print axioms Conway99.Correspondence.quadratic_defect_lower
#print axioms Conway99.Correspondence.three_fifty_of_defect_concentration
#print axioms Conway99.Correspondence.spectral_defect_source_compress
#print axioms Conway99.Correspondence.spectral_defect_second_upper
#print axioms Conway99.Correspondence.spectral_defect_variance_lower
#print axioms Conway99.Correspondence.three_fifty_of_grids
#print axioms Conway99.Correspondence.three_fifty_period_barrier
#print axioms Conway99.Correspondence.seidel_cast
#print axioms Conway99.Correspondence.seidel_kernel_iff
#print axioms Conway99.Correspondence.SeidelSplit.formula
#print axioms Conway99.Correspondence.SeidelSplit.unique
#print axioms Conway99.Correspondence.SeidelSplit.moments
#print axioms Conway99.Correspondence.seidel_formula_split
#print axioms Conway99.Correspondence.seidel_split_iff
#print axioms Conway99.Correspondence.seidel_mass
#print axioms Conway99.Correspondence.seidel_orthogonal
#print axioms Conway99.Correspondence.seidel_centered_lift
#print axioms Conway99.Correspondence.seidel_image_iff
#print axioms Conway99.Correspondence.SeidelSplit.length
#print axioms Conway99.Correspondence.SeidelSplit.signed
#print axioms Conway99.Correspondence.seidel_signed_mass
#print axioms Conway99.Correspondence.seidel_disjoint_iff
#print axioms Conway99.Correspondence.seidel_mass_point
#print axioms Conway99.Correspondence.seidel_mass_le
#print axioms Conway99.Correspondence.seidel_binary_iff
#print axioms Conway99.Correspondence.seidel_twos
#print axioms Conway99.Correspondence.seidel_one_ker
#print axioms Conway99.Correspondence.seidel_ternary
#print axioms Conway99.Correspondence.seidel_semigroup
#print axioms Conway99.Correspondence.seidel_ternary_equality
#print axioms Conway99.Correspondence.seidel_signed_ker
#print axioms Conway99.Correspondence.SeidelSplit.plus_ker
#print axioms Conway99.Correspondence.SeidelSplit.minus_ker
#print axioms Conway99.Correspondence.seidel_length_parity
#print axioms Conway99.Correspondence.seidel_length_seven
#print axioms Conway99.Correspondence.seidel_length_short
#print axioms Conway99.Correspondence.seidel_length
#print axioms Conway99.Correspondence.seidel_length_equality
#print axioms Conway99.Correspondence.seidel_hole_square
#print axioms Conway99.Correspondence.seidel_hole_parity
#print axioms Conway99.Correspondence.seidel_hole_nonzero
#print axioms Conway99.Correspondence.seidel_odd_cost
#print axioms Conway99.Correspondence.seidel_even_cost
#print axioms Conway99.Correspondence.seidel_hole_bound
#print axioms Conway99.Correspondence.seidel_hole_charges
#print axioms Conway99.Correspondence.seidel_signs_zero
#print axioms Conway99.Correspondence.seidel_signs_unit
#print axioms Conway99.Correspondence.seidel_signs_sum
#print axioms Conway99.Correspondence.seidel_signs_cast
#print axioms Conway99.Correspondence.seidel_signs_range
#print axioms Conway99.Correspondence.seidel_range_ker
#print axioms Conway99.Correspondence.seidel_signs_oriented
#print axioms Conway99.Correspondence.seidel_signs_kernel_iff
#print axioms Conway99.Correspondence.seidel_signs_range_iff
#print axioms Conway99.Correspondence.seidel_signed_subset
#print axioms Conway99.Correspondence.seidel_minimal_sum
#print axioms Conway99.Correspondence.seidel_range_ker_iff
#print axioms Conway99.Ternary.Wing.mem_side
#print axioms Conway99.Ternary.Wing.away
#print axioms Conway99.Ternary.Wing.mate
#print axioms Conway99.Ternary.Wing.three_entries
#print axioms Conway99.Ternary.Wing.exchange
#print axioms Conway99.Ternary.Wing.center
#print axioms Conway99.Ternary.Wing.squares
#print axioms Conway99.Ternary.Wing.balance
#print axioms Conway99.Ternary.Wing.three_square
#print axioms Conway99.Ternary.Wing.contact_bound
#print axioms Conway99.Ternary.Wing.pair_bound
#print axioms Conway99.Ternary.Wing.split_eval
#print axioms Conway99.Ternary.Wing.balance_energy
#print axioms Conway99.Ternary.Wing.narrow_energy
#print axioms Conway99.Ternary.Wing.signed_cast
#print axioms Conway99.Ternary.Wing.signed_zero
#print axioms Conway99.Ternary.Wing.signed_neg
#print axioms Conway99.Ternary.Wing.signed_sum
#print axioms Conway99.Ternary.Wing.signed_mass
#print axioms Conway99.Ternary.Wing.fiber_neg
#print axioms Conway99.Ternary.Wing.split_sum
#print axioms Conway99.Ternary.Wing.side_mark
#print axioms Conway99.Ternary.Wing.signed_split
#print axioms Conway99.Ternary.Wing.signed_row
#print axioms Conway99.Ternary.Wing.signed_center
#print axioms Conway99.Ternary.Wing.signed_energy
#print axioms Conway99.Ternary.Wing.side_sub
#print axioms Conway99.Ternary.Wing.zero_of_short
#print axioms Conway99.Ternary.Wing.repeated
#print axioms Conway99.Ternary.Wing.few
#print axioms Conway99.Ternary.Wing.generator_zero
#print axioms Conway99.Ternary.Wing.generator_outside
#print axioms Conway99.Ternary.Wing.generator_one
#print axioms Conway99.Ternary.Wing.kernel_iff
#print axioms Conway99.Ternary.Wing.independent
#print axioms Conway99.Correspondence.rootBall_card
#print axioms Conway99.Correspondence.rootBall_proper
#print axioms Conway99.Correspondence.rootBall_internal
#print axioms Conway99.Correspondence.rootBall_local
#print axioms Conway99.Correspondence.root_classes
#print axioms Conway99.Correspondence.root_ceiling
