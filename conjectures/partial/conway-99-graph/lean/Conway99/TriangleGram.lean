module

public import Conway99.IntegerAdjacency

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Triangle (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ := {L // L ∈ G.triangleFinset}

def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (L M : Finset V) : ℕ :=
  ((L ×ˢ M).filter fun p => G.Adj p.1 p.2).card

def neighborsIn (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (L : Finset V) : ℕ :=
  (L.filter fun v => G.Adj u v).card

theorem triangle_adj (L : Triangle G) {u v : V} (hu : u ∈ L.1) (hv : v ∈ L.1) (h : u ≠ v) :
    G.Adj u v := ((G.mem_triangleFinset).mp L.2).2 u hu v hv h

theorem triangle_card (L : Triangle G) : L.1.card = 3 := ((G.mem_triangleFinset).mp L.2).1

theorem common_unique (hG : IsConway99 G) {u v x y : V} (huv : G.Adj u v) (hx : G.Adj u x)
    (hx' : G.Adj v x) (hy : G.Adj u y) (hy' : G.Adj v y) : x = y := by
  have h := hG.card_commonNeighborFinset_adj huv
  exact Finset.card_le_one.mp h.le x ((G.mem_commonNeighborFinset).mpr ⟨hx, hx'⟩) y
    ((G.mem_commonNeighborFinset).mpr ⟨hy, hy'⟩)

theorem mem_of_two_adj (hG : IsConway99 G) (L : Triangle G) {w u v : V} (hu : u ∈ L.1)
    (hv : v ∈ L.1) (huv : u ≠ v) (hwu : G.Adj w u) (hwv : G.Adj w v) : w ∈ L.1 := by
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ L.1, x ∉ ({u, v} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have h1 : L.1.card ≤ ({u, v} : Finset V).card := Finset.card_le_card hcon
    rw [triangle_card, Finset.card_pair huv] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  have h := common_unique hG (triangle_adj L hu hv huv) (G.symm hwu) (G.symm hwv)
    (triangle_adj L hu hx (Ne.symm hne.1)) (triangle_adj L hv hx (Ne.symm hne.2))
  rwa [h]

theorem neighborsIn_le_one (hG : IsConway99 G) (L : Triangle G) {u : V} (hu : u ∉ L.1) :
    neighborsIn G u L.1 ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  rw [Finset.mem_filter] at hx hy
  by_contra hxy
  exact hu (mem_of_two_adj hG L hx.1 hy.1 hxy hx.2 hy.2)

theorem neighborsIn_of_mem (L : Triangle G) {u : V} (hu : u ∈ L.1) :
    neighborsIn G u L.1 = 2 := by
  have h : (L.1.filter fun v => G.Adj u v) = L.1.erase u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(G.ne_of_adj h2).symm, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, triangle_adj L hu h2 h1.symm⟩
  rw [neighborsIn, h, Finset.card_erase_of_mem hu, triangle_card]

theorem triangle_eq (hG : IsConway99 G) (L M : Triangle G) {u v : V} (huv : u ≠ v)
    (h1 : u ∈ L.1) (h2 : v ∈ L.1) (h3 : u ∈ M.1) (h4 : v ∈ M.1) : L = M := by
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [triangle_card, triangle_card])
  intro w hw
  by_cases hwu : w = u
  · rwa [hwu]
  by_cases hwv : w = v
  · rwa [hwv]
  exact mem_of_two_adj hG M h3 h4 huv (triangle_adj L hw h1 hwu) (triangle_adj L hw h2 hwv)

omit [Fintype V] [DecidableEq V] in
theorem crossEdges_eq_sum (L M : Finset V) : crossEdges G L M = ∑ u ∈ L, neighborsIn G u M := by
  unfold crossEdges neighborsIn
  simp only [Finset.card_filter]
  rw [Finset.sum_product]

theorem crossEdges_disjoint (hG : IsConway99 G) (L M : Triangle G) (h : Disjoint L.1 M.1) :
    crossEdges G L.1 M.1 ≤ 3 := by
  rw [crossEdges_eq_sum, ← triangle_card L, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun u hu => neighborsIn_le_one hG M (Finset.disjoint_left.mp h hu)

theorem crossEdges_meet (hG : IsConway99 G) (L M : Triangle G) (hne : L ≠ M)
    (h : ¬ Disjoint L.1 M.1) : (L.1 ∩ M.1).card = 1 ∧ crossEdges G L.1 M.1 = 4 := by
  obtain ⟨u, huL, huM⟩ := Finset.not_disjoint_iff.mp h
  have hint : ∀ v ∈ L.1, v ≠ u → v ∉ M.1 := fun v hv hvu hvM =>
    hne (triangle_eq hG L M hvu hv huL hvM huM)
  constructor
  · rw [Finset.card_eq_one]
    refine ⟨u, ?_⟩
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hvu
      exact hint v h1 hvu h2
    · rintro rfl
      exact ⟨huL, huM⟩
  · rw [crossEdges_eq_sum, ← Finset.add_sum_erase _ _ huL, neighborsIn_of_mem M huM]
    have h1 : ∀ v ∈ L.1.erase u, neighborsIn G v M.1 = 1 := by
      intro v hv
      rw [Finset.mem_erase] at hv
      have h2 := neighborsIn_le_one hG M (hint v hv.2 hv.1)
      have h3 : 0 < neighborsIn G v M.1 :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huM, triangle_adj L hv.2 huL hv.1⟩⟩
      omega
    rw [Finset.sum_congr rfl h1, ← Finset.card_eq_sum_ones, Finset.card_erase_of_mem huL,
      triangle_card]

omit [Fintype V] [DecidableEq V] in
theorem crossEdges_comm (L M : Finset V) : crossEdges G L M = crossEdges G M L := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.symm hp.2⟩
  · intro p _ q _ hpq
    exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, G.symm hp.2], rfl⟩

def incidence (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V (Triangle G) ℤ :=
  Matrix.of fun u L => if u ∈ L.1 then 1 else 0

def ones (m n : Type*) : Matrix m n ℤ := Matrix.of fun _ _ => 1

def triangleGram (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix (Triangle G) (Triangle G) ℤ :=
  Matrix.of fun L M => 3 * ((L.1 ∩ M.1).card : ℤ) - crossEdges G L.1 M.1 + 1

def profile (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V (Triangle G) ℤ :=
  Matrix.of fun u L => 1 + 3 * (3 * (if u ∈ L.1 then 1 else 0) - neighborsIn G u L.1)

theorem adj_mul_incidence (u : V) (L : Triangle G) :
    (G.adjMatrix ℤ * incidence G) u L = neighborsIn G u L.1 := by
  simp only [Matrix.mul_apply, incidence, Matrix.of_apply, SimpleGraph.adjMatrix_apply,
    neighborsIn, Finset.card_filter]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ L.1)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ L.1), add_zero]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  · intro x hx
    simp [(Finset.mem_filter.mp hx).2]

theorem profile_eq : profile G =
    ones V (Triangle G) + (9 : ℤ) • incidence G - (3 : ℤ) • (G.adjMatrix ℤ * incidence G) := by
  ext u L
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, adj_mul_incidence]
  simp only [profile, ones, incidence, Matrix.of_apply, smul_eq_mul]
  ring

theorem incidence_gram (L M : Triangle G) :
    ((incidence G)ᵀ * incidence G) L M = ((L.1 ∩ M.1).card : ℤ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence, Matrix.of_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
    mul_one]

theorem incidence_cross (L M : Triangle G) :
    ((incidence G)ᵀ * (G.adjMatrix ℤ * incidence G)) L M = crossEdges G L.1 M.1 := by
  rw [Matrix.mul_apply, crossEdges_eq_sum]
  push_cast
  simp only [adj_mul_incidence]
  simp only [Matrix.transpose_apply, incidence, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem triangleGram_eq : triangleGram G = (3 : ℤ) • ((incidence G)ᵀ * incidence G) -
    (incidence G)ᵀ * (G.adjMatrix ℤ * incidence G) + ones (Triangle G) (Triangle G) := by
  ext L M
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, incidence_gram, incidence_cross]
  rfl

theorem exists_triangle (hG : IsConway99 G) {u v : V} (h : G.Adj u v) :
    ∃ L : Triangle G, u ∈ L.1 ∧ v ∈ L.1 := by
  have h1 := hG.card_commonNeighborFinset_adj h
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (h1 ▸ Nat.one_pos)
  rw [G.mem_commonNeighborFinset] at hw
  refine ⟨⟨{u, v, w}, ?_⟩, by simp, by simp⟩
  rw [G.mem_triangleFinset]
  have h2 := G.ne_of_adj h
  have h3 := G.ne_of_adj hw.1
  have h4 := G.ne_of_adj hw.2
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [h2, h3]), Finset.card_pair h4], ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact h
    | exact G.symm h
    | exact hw.1
    | exact G.symm hw.1
    | exact hw.2
    | exact G.symm hw.2

theorem incidence_pair (hG : IsConway99 G) {u v : V} (huv : u ≠ v) :
    (incidence G * (incidence G)ᵀ) u v = G.adjMatrix ℤ u v := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence, Matrix.of_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj u v
  · obtain ⟨L, h1, h2⟩ := exists_triangle hG h
    rw [Finset.sum_eq_single L]
    · simp [h1, h2, h]
    · intro M _ hM
      by_cases h3 : u ∈ M.1 <;> by_cases h4 : v ∈ M.1 <;> simp only [h3, h4, ↓reduceIte, mul_zero,
        zero_mul]
      exact absurd (triangle_eq hG M L huv h3 h4 h1 h2) hM
    · intro h3
      exact absurd (Finset.mem_univ L) h3
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun M _ => ?_
    by_cases h3 : u ∈ M.1 <;> by_cases h4 : v ∈ M.1 <;> simp only [h3, h4, ↓reduceIte, mul_zero,
      zero_mul]
    exact absurd (triangle_adj M h3 h4 huv) h

theorem sum_incidence (L : Triangle G) : ∑ v, incidence G v L = 3 := by
  simp only [incidence, Matrix.of_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, triangle_card]
  rfl

theorem sum_adj (hG : IsConway99 G) (u : V) : ∑ v, G.adjMatrix ℤ u v = 14 := by
  have h := hG.degree_eq u
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
  rw [Finset.card_filter] at h
  have h1 := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h1
  exact h1

theorem incidence_diag (hG : IsConway99 G) (u : V) :
    (incidence G * (incidence G)ᵀ) u u = 7 := by
  have h1 : ∑ v, (incidence G * (incidence G)ᵀ) u v = 3 * (incidence G * (incidence G)ᵀ) u u := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← Finset.mul_sum, sum_incidence]
    simp only [incidence, Matrix.of_apply]
    split_ifs <;> norm_num
  have h2 : ∑ v ∈ Finset.univ.erase u, (incidence G * (incidence G)ᵀ) u v = 14 := by
    rw [Finset.sum_congr rfl fun v hv => incidence_pair hG (Finset.ne_of_mem_erase hv).symm,
      ← sum_adj hG u, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp [G.not_adj_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), h2] at h1
  omega

theorem incidence_mul_transpose (hG : IsConway99 G) :
    incidence G * (incidence G)ᵀ = (7 : ℤ) • 1 + G.adjMatrix ℤ := by
  ext u v
  by_cases h : u = v
  · subst h
    rw [incidence_diag hG, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    simp [G.not_adj_self]
  · rw [incidence_pair hG h, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h]
    simp

theorem adj_sq (hG : IsConway99 G) : G.adjMatrix ℤ * G.adjMatrix ℤ =
    (12 : ℤ) • 1 + (2 : ℤ) • ones V V - G.adjMatrix ℤ := by
  ext u v
  rw [Matrix.mul_apply, adjMatrix_int_sq hG]
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [ones, Matrix.of_apply, smul_eq_mul, mul_one]

theorem adj_mul_ones (hG : IsConway99 G) (κ : Type*) :
    G.adjMatrix ℤ * ones V κ = (14 : ℤ) • ones V κ := by
  ext u v
  simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact sum_adj hG u

theorem ones_mul_incidence (κ : Type*) :
    ones κ V * incidence G = (3 : ℤ) • ones κ (Triangle G) := by
  ext u v
  simp only [Matrix.mul_apply, ones, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
    mul_one]
  exact sum_incidence v

theorem adj_mul_profile (hG : IsConway99 G) :
    G.adjMatrix ℤ * profile G = (-4 : ℤ) • profile G := by
  rw [profile_eq]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, adj_mul_ones hG]
  rw [← Matrix.mul_assoc (G.adjMatrix ℤ) (G.adjMatrix ℤ), adj_sq hG]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ones_mul_incidence]
  module

theorem incidence_mul_profile :
    (incidence G)ᵀ * profile G = (3 : ℤ) • triangleGram G := by
  have h : (incidence G)ᵀ * ones V (Triangle G) = (3 : ℤ) • ones (Triangle G) (Triangle G) := by
    have h1 := congrArg Matrix.transpose (ones_mul_incidence (G := G) (Triangle G))
    rw [Matrix.transpose_mul] at h1
    exact h1
  rw [profile_eq, triangleGram_eq]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, h]
  module

theorem ones_mul_profile (hG : IsConway99 G) (κ : Type*) : ones κ V * profile G = 0 := by
  have h1 : ones κ V * G.adjMatrix ℤ = (14 : ℤ) • ones κ V := by
    ext k u
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
      mul_one]
    rw [← sum_adj hG u]
    exact Finset.sum_congr rfl fun v _ => by simp [G.adj_comm u v]
  have h2 : (18 : ℤ) • (ones κ V * profile G) = 0 := by
    have h3 := congrArg (ones κ V * ·) (adj_mul_profile hG)
    simp only [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul] at h3
    have h4 : (18 : ℤ) • (ones κ V * profile G) =
        (14 : ℤ) • (ones κ V * profile G) - (-4 : ℤ) • (ones κ V * profile G) := by module
    rw [h4, h3, sub_self]
  ext k L
  have h3 := congrFun (congrFun h2 k) L
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h3
  rw [Matrix.zero_apply]
  omega

theorem triangleGram_symm : (triangleGram G)ᵀ = triangleGram G := by
  ext L M
  simp only [Matrix.transpose_apply, triangleGram, Matrix.of_apply, Finset.inter_comm M.1 L.1,
    crossEdges_comm M.1 L.1]

theorem profile_gram (hG : IsConway99 G) :
    (profile G)ᵀ * profile G = (63 : ℤ) • triangleGram G := by
  have hA : (G.adjMatrix ℤ)ᵀ = G.adjMatrix ℤ := G.adjMatrix_isSymm ℤ
  have h1 : (profile G)ᵀ = ones (Triangle G) V + (9 : ℤ) • (incidence G)ᵀ -
      (3 : ℤ) • ((incidence G)ᵀ * G.adjMatrix ℤ) := by
    rw [profile_eq, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, hA]
    rfl
  rw [h1, Matrix.sub_mul, Matrix.add_mul, ones_mul_profile hG, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, adj_mul_profile hG, Matrix.mul_smul, incidence_mul_profile]
  module

theorem triangleGram_sq (hG : IsConway99 G) :
    triangleGram G * triangleGram G = (21 : ℤ) • triangleGram G := by
  have h1 : (profile G)ᵀ * incidence G = (3 : ℤ) • triangleGram G := by
    have h := congrArg Matrix.transpose (incidence_mul_profile (G := G))
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      triangleGram_symm] at h
  have h2 : (9 : ℤ) • (triangleGram G * triangleGram G) =
      (9 : ℤ) • ((21 : ℤ) • triangleGram G) := by
    calc (9 : ℤ) • (triangleGram G * triangleGram G)
        = ((3 : ℤ) • triangleGram G) * ((3 : ℤ) • triangleGram G) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          norm_num
      _ = (profile G)ᵀ * ((incidence G * (incidence G)ᵀ) * profile G) := by
          rw [← h1]
          nth_rw 2 [h1]
          rw [← incidence_mul_profile]
          simp only [Matrix.mul_assoc]
      _ = (9 : ℤ) • ((21 : ℤ) • triangleGram G) := by
          rw [incidence_mul_transpose hG, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
            adj_mul_profile hG, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, profile_gram hG]
          module
  exact smul_right_injective _ (by norm_num) h2

theorem incidence_mul_gram (hG : IsConway99 G) : incidence G * triangleGram G = profile G := by
  have h : (3 : ℤ) • (incidence G * triangleGram G) = (3 : ℤ) • profile G := by
    rw [← Matrix.mul_smul, ← incidence_mul_profile, ← Matrix.mul_assoc, incidence_mul_transpose hG,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, adj_mul_profile hG]
    module
  exact smul_right_injective _ (by norm_num) h

theorem profile_mul_gram (hG : IsConway99 G) :
    profile G * triangleGram G = (21 : ℤ) • profile G := by
  rw [← incidence_mul_gram hG, Matrix.mul_assoc, triangleGram_sq hG, Matrix.mul_smul]

theorem ones_mul_gram (hG : IsConway99 G) (κ : Type*) :
    ones κ (Triangle G) * triangleGram G = 0 := by
  have h : (3 : ℤ) • (ones κ (Triangle G) * triangleGram G) = 0 := by
    rw [← Matrix.smul_mul, ← ones_mul_incidence, Matrix.mul_assoc, incidence_mul_gram hG,
      ones_mul_profile hG]
  ext k L
  have h3 := congrFun (congrFun h k) L
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h3
  rw [Matrix.zero_apply]
  omega

end Conway99
