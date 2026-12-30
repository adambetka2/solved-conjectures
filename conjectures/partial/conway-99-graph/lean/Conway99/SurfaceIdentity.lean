module

public import Conway99.SurfaceClasses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "Φ" => transposeSum V
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

lemma corner_pairs (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (separated G).filter (fun r => corners G r = corners G (x,y)) =
      {(x,y),(y,x),(u,v),(v,u)} := by
  have s {x u y v : V} (q : circuit G x u y v) : (x,y) ∈ separated G :=
    mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩⟩
  ext ⟨i,j⟩
  rw [mem_filter,corners_circuit h q]
  constructor
  · rintro ⟨m,e⟩
    have n := Diagonal.mem_across.mp (mem_filter.mp m).2
    have k : i ∈ corners G (i,j) ∧ j ∈ corners G (i,j) := by simp [corners]
    rw [e] at k
    simp only [mem_insert,mem_singleton] at k
    obtain ⟨d,g⟩ := n
    obtain ⟨_,_,e1,e2,e3,e4⟩ := q
    change i ≠ j at d
    change ¬ G.Adj i j at g
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    rcases k with ⟨rfl|rfl|rfl|rfl,rfl|rfl|rfl|rfl⟩
    · exact (d rfl).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact (g e1).elim
    · exact (g e4.symm).elim
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact (d rfl).elim
    · exact (g e2.symm).elim
    · exact (g e3).elim
    · exact (g e1.symm).elim
    · exact (g e2).elim
    · exact (d rfl).elim
    · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    · exact (g e4).elim
    · exact (g e3.symm).elim
    · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · exact (d rfl).elim
  · intro t
    simp only [mem_insert,mem_singleton] at t
    rcases t with t|t|t|t <;> rw [t]
    · exact ⟨s q,corners_circuit h q⟩
    · refine ⟨s q.rot.rot,(corners_circuit h q.rot.rot).trans ?_⟩
      ext i; simp only [mem_insert,mem_singleton]; tauto
    · refine ⟨s q.rot,(corners_circuit h q.rot).trans ?_⟩
      ext i; simp only [mem_insert,mem_singleton]; tauto
    · refine ⟨s q.rot.rot.rot,(corners_circuit h q.rot.rot.rot).trans ?_⟩
      ext i; simp only [mem_insert,mem_singleton]; tauto

lemma corner_circuit (h : G.IsSRGWith 99 14 1 2) {p : V × V} (m : p ∈ separated G) :
    ∃ u v, circuit G p.1 u p.2 v :=
  circuit_of_across h (mem_filter.mp m).2

lemma even_dimension_exact (h : G.IsSRGWith 99 14 1 2) : finrank 𝔽 (S) = 2079 := by
  let T := (separated G).image (corners G)
  have c : 8316 ≤ T.card * 4 := by
    rw [← separated_card h,card_eq_sum_card_image (corners G),← smul_eq_mul,← sum_const]
    refine sum_le_sum fun t m => ?_
    obtain ⟨⟨x,y⟩,mp,rfl⟩ := mem_image.mp m
    obtain ⟨u,v,q⟩ := corner_circuit h mp
    rw [corner_pairs h q]
    exact card_le_four
  let f : S →ₗ[𝔽] (T → 𝔽) :=
    { toFun := fun X t => X.1 (Classical.choose (mem_image.mp t.2)).1
        (Classical.choose (mem_image.mp t.2)).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have o : Function.Surjective f := by
    intro g
    let X : Matrix V V 𝔽 := Matrix.of fun x y => if m : (x,y) ∈ separated G then
      g ⟨corners G (x,y),mem_image_of_mem _ m⟩ else 0
    have value {p : V × V} (m : p ∈ separated G) :
        X p.1 p.2 = g ⟨corners G p,mem_image_of_mem _ m⟩ := dite_eq_left m
    have zero {p : V × V} (m : p ∉ separated G) : X p.1 p.2 = 0 := dite_eq_right m
    have same {p r : V × V} (m : p ∈ separated G) (n : r ∈ separated G)
        (e : corners G p = corners G r) : X p.1 p.2 = X r.1 r.2 := by
      rw [value m,value n]
      exact congrArg g (Subtype.ext e)
    have mem {x u y v : V} (q : circuit G x u y v) : (x,y) ∈ separated G :=
      mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩⟩
    have p : X ∈ S := by
      refine ⟨fun x y => ?_,fun x => ?_,fun x y e => ?_,fun x u y v q => ?_⟩
      · by_cases m : (x,y) ∈ separated G
        · obtain ⟨u,v,q⟩ := corner_circuit h m
          refine same m (mem q.rot.rot) ?_
          rw [corners_circuit h q,corners_circuit h q.rot.rot]
          ext i; simp only [mem_insert,mem_singleton]; tauto
        · have n : (y,x) ∉ separated G := fun n => m <| by
            obtain ⟨u,v,q⟩ := corner_circuit h n
            exact mem q.rot.rot
          exact (zero m).trans (zero n).symm
      · exact zero (p := (x,x)) fun m => (Diagonal.mem_across.mp (mem_filter.mp m).2).1 rfl
      · exact zero (p := (x,y)) fun m => (Diagonal.mem_across.mp (mem_filter.mp m).2).2 e
      · refine same (mem q) (mem q.rot) ?_
        rw [corners_circuit h q,corners_circuit h q.rot]
        ext i; simp only [mem_insert,mem_singleton]; tauto
    refine ⟨⟨X,p⟩,?_⟩
    funext t
    have w := Classical.choose_spec (mem_image.mp t.2)
    change X _ _ = g t
    rw [value w.1]
    exact congrArg g (Subtype.ext w.2)
  have d := LinearMap.finrank_le_finrank_of_surjective o
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at d
  have e := even_dimension h
  omega

omit [DecidableEq V] in
lemma symmetric_pair {X Y : Matrix V V 𝔽} (p : ∀ i j, X i j = X j i) (q : ∀ i j, Y i j = Y j i)
    (z : ∀ i, Y i i = 0) : entryForm V X Y = 0 := by
  rw [form_apply,← sum_product']
  refine sum_involution (fun r _ => (r.2,r.1)) (fun r _ => ?_) (fun r _ n e => n ?_)
    (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) fun _ _ => rfl
  · rw [p r.2 r.1,q r.2 r.1,two_same]
  · have i : r.1 = r.2 := (congrArg Prod.fst e).symm
    rw [i,z,mul_zero]

lemma balanced_pair (h : G.IsSRGWith 99 14 1 2) {X Y : Matrix V V 𝔽}
    (p : Φ X ∈ balancedPairs G) (q : Y ∈ S) : entryForm V X Y = 0 := by
  have s : entryForm V X Y = ∑ r ∈ separated G, X r.1 r.2 * Y r.1 r.2 := by
    rw [form_apply,← sum_product']
    symm
    refine sum_subset (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) fun r _ n => ?_
    have z : Y r.1 r.2 = 0 := by
      by_cases i : r.1 = r.2
      · rw [i]; exact q.2.1 _
      by_cases e : G.Adj r.1 r.2
      · exact q.2.2.1 _ _ e
      exact (n (mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr ⟨i,e⟩⟩)).elim
    rw [z,mul_zero]
  rw [s,← sum_fiberwise_of_maps_to (g := corners G) (t := (separated G).image (corners G))
    fun r m => mem_image_of_mem _ m]
  refine sum_eq_zero fun t m => ?_
  obtain ⟨⟨x,y⟩,mp,rfl⟩ := mem_image.mp m
  obtain ⟨u,v,c⟩ := corner_circuit h mp
  rw [corner_pairs h c]
  have d1 := c.1
  have d2 := c.2.1
  have d3 := c.2.2.1.ne
  have d4 := c.2.2.2.1.ne
  have d5 := c.2.2.2.2.1.ne
  have d6 := c.2.2.2.2.2.ne
  rw [sum_insert (by simp [d1,d3,d6.symm]),sum_insert (by simp [d4.symm,d5]),
    sum_insert (by simp [d2]),sum_singleton]
  have e1 : Y y x = Y x y := q.1 y x
  have e2 : Y u v = Y x y := (q.2.2.2 _ _ _ _ c).symm
  have e3 : Y v u = Y x y := (q.1 v u).trans e2
  have b := p.2.2 _ _ _ _ c
  rw [transpose_sum_apply,transpose_sum_apply] at b
  change X x y * Y x y + (X y x * Y y x + (X u v * Y u v + X v u * Y v u)) = 0
  rw [e1,e2,e3]
  linear_combination Y x y * b + two_same ((X u v + X v u) * Y x y)

omit [DecidableEq V] in
lemma half_exists {Y : Matrix V V 𝔽} (p : ∀ i j, Y i j = Y j i) (z : ∀ i, Y i i = 0) :
    ∃ X, Φ X = Y := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine ⟨Matrix.of fun i j => if i < j then Y i j else 0,?_⟩
  ext i j
  rw [transpose_sum_apply]
  simp only [Matrix.of_apply]
  rcases lt_trichotomy i j with r|r|r
  · rw [ite_eq_left r,ite_eq_right r.asymm,add_zero]
  · subst r; simp [z]
  · rw [ite_eq_right r.asymm,ite_eq_left r,zero_add,p]

lemma transpose_sum_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (LinearMap.range (Φ)) ≤ 4851 := by
  let g : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) :=
    { toFun := fun X i => X i i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have a := LinearMap.finrank_range_add_finrank_ker (Φ)
  have b := image_dimension (LinearMap.ker (Φ)) g
  have l : LinearMap.range (Φ) ≤ LinearMap.ker (Φ) ⊓ LinearMap.ker g := by
    rintro _ ⟨X,rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
    · ext i j
      rw [transpose_sum_apply,transpose_sum_apply,transpose_sum_apply,Matrix.zero_apply]
      linear_combination two_same (X i j + X j i)
    · funext i
      exact two_same _
  have o : (LinearMap.ker (Φ)).map g = ⊤ := by
    rw [eq_top_iff]
    intro f _
    refine ⟨diagonal f,LinearMap.mem_ker.mpr ?_,?_⟩
    · ext i j
      rw [transpose_sum_apply,Matrix.zero_apply]
      by_cases e : i = j
      · rw [e,two_same]
      · rw [diagonal_apply_ne _ e,diagonal_apply_ne _ (Ne.symm e),add_zero]
    · funext i
      exact diagonal_apply_eq f i
  rw [o,finrank_top,Module.finrank_fintype_fun_eq_card,h.card] at b
  rw [Module.finrank_matrix,h.card] at a
  simp only [Module.finrank_self,mul_one] at a
  have k := Submodule.finrank_mono l
  omega

omit [DecidableEq V] in
lemma between_lower {K : Type*} [Field K] (P Q : Matrix V V K) (r s : ℕ)
    (B : Matrix V (Fin r) K) (C : Matrix V (Fin s) K) (b : Function.Injective B.mulVecLin)
    (c : Function.Injective C.mulVecLin) (p : P * B = B) (q : Qᵀ * C = C) :
    r * s ≤ finrank K (LinearMap.range (between P Q)) := by
  let f : Matrix (Fin r) (Fin s) K →ₗ[K] LinearMap.range (between P Q) :=
    { toFun := fun X => ⟨B * X * Cᵀ,B * X * Cᵀ,by
        change P * (B * X * Cᵀ) * Q = B * X * Cᵀ
        have t : Cᵀ * Q = Cᵀ := by
          have u := congrArg transpose q
          rwa [transpose_mul,transpose_transpose] at u
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p,Matrix.mul_assoc (B * X),t]⟩
      map_add' := fun X Y => Subtype.ext (by
        change B * (X + Y) * Cᵀ = B * X * Cᵀ + B * Y * Cᵀ
        rw [Matrix.mul_add,Matrix.add_mul])
      map_smul' := fun a X => Subtype.ext (by
        change B * (a • X) * Cᵀ = a • (B * X * Cᵀ)
        rw [Matrix.mul_smul,Matrix.smul_mul]) }
  have cancel {n t : ℕ} (M : Matrix V (Fin n) K) (m : Function.Injective M.mulVecLin)
      (Y : Matrix (Fin n) V K) (z : M * Y = 0) : Y = 0 := by
    ext i j
    have u : M.mulVecLin (fun k => Y k j) = M.mulVecLin 0 := by
      rw [map_zero]
      funext x
      exact congrFun (congrFun z x) j
    exact congrFun (m u) i
  have i : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro X m
    have z : B * X * Cᵀ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp m)
    rw [Matrix.mul_assoc] at z
    have w := cancel (t := 0) B b _ z
    have y : C * Xᵀ = 0 := by
      have u := congrArg transpose w
      rwa [transpose_mul,transpose_transpose,transpose_zero] at u
    rw [Submodule.mem_bot]
    ext i j
    have u : C.mulVecLin (fun k => X i k) = C.mulVecLin 0 := by
      rw [map_zero]
      funext x
      exact congrFun (congrFun y x) i
    exact congrFun (c u) j
  have d := LinearMap.finrank_le_finrank_of_injective i
  rw [Module.finrank_matrix] at d
  simpa using d

omit [DecidableEq V] in
lemma range_frame {K : Type*} [Field K] (M : Matrix V V K) (e : M * M = M) :
    ∃ B : Matrix V (Fin (finrank K (LinearMap.range M.mulVecLin))) K,
      Function.Injective B.mulVecLin ∧ M * B = B := by
  let b := finBasis K (LinearMap.range M.mulVecLin)
  refine ⟨Matrix.of fun i j => (b j : V → K) i,?_,?_⟩
  · rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro f m
    have z : ∑ j, f j • b j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      funext i
      have t := congrFun (LinearMap.mem_ker.mp m) i
      change ∑ j, (b j : V → K) i * f j = 0 at t
      rw [Finset.sum_apply]
      refine Eq.trans (sum_congr rfl fun j _ => ?_) t
      exact mul_comm (f j) ((b j : V → K) i)
    rw [Submodule.mem_bot]
    funext j
    exact Fintype.linearIndependent_iff.mp b.linearIndependent f z j
  · ext i j
    obtain ⟨g,r⟩ := (b j).2
    have s : M *ᵥ (b j : V → K) = b j := by
      rw [← r,mulVecLin_apply,mulVec_mulVec,e]
    exact congrFun s i

lemma binary_corank_lower (h : G.IsSRGWith 99 14 1 2) :
    45 ≤ finrank 𝔽 (LinearMap.range (1 + A).mulVecLin) := by
  have a := LinearMap.finrank_range_add_finrank_ker (A).mulVecLin
  have b := finrank_binaryImage h
  change finrank 𝔽 (LinearMap.range (A).mulVecLin) = 54 at b
  have l : LinearMap.ker (A).mulVecLin ≤ LinearMap.range (1 + A).mulVecLin := by
    intro f m
    have z : A *ᵥ f = 0 := LinearMap.mem_ker.mp m
    exact ⟨f,by rw [mulVecLin_apply,add_mulVec,one_mulVec,z,add_zero]⟩
  have k := Submodule.finrank_mono l
  rw [Module.finrank_fintype_fun_eq_card,h.card] at a
  omega

lemma moved_dimension (h : G.IsSRGWith 99 14 1 2) :
    2430 ≤ finrank 𝔽 ((LinearMap.range (Φ)).map (D)) := by
  have e := binaryAdj_sq h
  have o : (1 + A) * (1 + A) = 1 + A := by
    have t : (1 + A) * (1 + A) = 1 + A * A + (A + A) := by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
      abel
    rw [t,e,matrix_same,add_zero]
  have z : A * (1 + A) = 0 := by rw [Matrix.mul_add,Matrix.mul_one,e,matrix_same]
  have w : (1 + A) * A = 0 := by rw [Matrix.add_mul,Matrix.one_mul,e,matrix_same]
  have s : (1 + A)ᵀ = 1 + A := by
    rw [transpose_add,transpose_one,_root_.SimpleGraph.transpose_adjMatrix]
  obtain ⟨B,b,p⟩ := range_frame (A) e
  obtain ⟨C,c,q⟩ := range_frame (1 + A) o
  have l := between_lower (A) (1 + A) _ _ B C b c p (by rw [s,q])
  have r : finrank 𝔽 (LinearMap.range (A).mulVecLin) = 54 := finrank_binaryImage h
  have t := binary_corank_lower h
  have m : (LinearMap.range (between (A) (1 + A))).map (Φ) ≤ (LinearMap.range (Φ)).map (D) := by
    rintro _ ⟨_,⟨X,rfl⟩,rfl⟩
    refine ⟨Φ (between (A) (1 + A) X),⟨_,rfl⟩,?_⟩
    rw [bracket_transpose_sum]
    congr 1
    change A * (A * X * (1 + A)) + A * X * (1 + A) * A = A * X * (1 + A)
    rw [Matrix.mul_assoc (A * X),w,Matrix.mul_zero,add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  have k := image_dimension (LinearMap.range (between (A) (1 + A))) (Φ)
  have n : LinearMap.range (between (A) (1 + A)) ⊓ LinearMap.ker (Φ) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨X,rfl⟩,y⟩
    let Y := A * X * (1 + A)
    have y1 : Y + Yᵀ = 0 := LinearMap.mem_ker.mp y
    have y2 : A * Y = Y := by
      change A * (A * X * (1 + A)) = _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e]
    have y3 : A * Yᵀ = 0 := by
      change A * (A * X * (1 + A))ᵀ = 0
      rw [transpose_mul,s,← Matrix.mul_assoc,z,Matrix.zero_mul]
    have y4 := congrArg (fun M => A * M) y1
    simp only [Matrix.mul_add,Matrix.mul_zero,y2,y3,add_zero] at y4
    exact y4
  rw [n,finrank_bot] at k
  have f := Submodule.finrank_mono m
  rw [r] at l
  have g : 54 * 45 ≤ 54 * finrank 𝔽 (LinearMap.range (1 + A).mulVecLin) :=
    Nat.mul_le_mul_left _ t
  omega

lemma fixed_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ((LinearMap.ker (D)).map (Φ)) ≤ 2421 := by
  have a := image_dimension (LinearMap.range (Φ)) (D)
  have b := moved_dimension h
  have c := transpose_sum_exact h
  have l : (LinearMap.ker (D)).map (Φ) ≤ LinearMap.range (Φ) ⊓ LinearMap.ker (D) := by
    rintro _ ⟨X,m,rfl⟩
    refine ⟨⟨X,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    rw [bracket_transpose_sum,LinearMap.mem_ker.mp m,map_zero]
  have k := Submodule.finrank_mono l
  omega

theorem commuting_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ↥(R) + finrank 𝔽 (S) ≤ 2421 + finrank 𝔽 ↥(I₂) := by
  let ψ : Matrix V V 𝔽 →ₗ[𝔽] (S →ₗ[𝔽] 𝔽) := LinearMap.lcomp 𝔽 𝔽 (S).subtype ∘ₗ entryForm V
  let L := LinearMap.ker (D) ⊓ LinearMap.ker ψ
  have a := image_dimension (LinearMap.ker (D)) ψ
  have b := image_dimension L (Φ)
  have c := image_dimension (LinearMap.ker (D)) (Φ)
  have s1 : LinearMap.ker (D) ⊓ LinearMap.ker (Φ) ≤ L ⊓ LinearMap.ker (Φ) := by
    rintro X ⟨m,n⟩
    refine ⟨⟨m,LinearMap.mem_ker.mpr ?_⟩,n⟩
    apply LinearMap.ext
    intro Y
    have t : Φ X = 0 := LinearMap.mem_ker.mp n
    refine symmetric_pair (fun i j => ?_) Y.2.1 Y.2.2.1
    have u := congrFun (congrFun t i) j
    rw [transpose_sum_apply,Matrix.zero_apply] at u
    exact CharTwo.add_eq_zero.mp u
  have s2 : (R) ≤ L.map (Φ) := by
    rintro Y ⟨p,q⟩
    obtain ⟨X,e⟩ := half_exists p.1 p.2.1
    have d : D Y = 0 := LinearMap.mem_ker.mp q
    have f : Φ (D X) = 0 := by rw [← bracket_transpose_sum,e,d]
    refine ⟨X + D X,⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · rw [map_add,bracket_twice h,matrix_same]
    · apply LinearMap.ext
      intro Z
      change entryForm V (X + D X) Z.1 = 0
      rw [map_add,LinearMap.add_apply,balanced_pair h (e ▸ p) Z.2,zero_add]
      refine symmetric_pair (fun i j => ?_) Z.2.1 Z.2.2.1
      have u := congrFun (congrFun f i) j
      rw [transpose_sum_apply,Matrix.zero_apply] at u
      exact CharTwo.add_eq_zero.mp u
    · rw [map_add,f,add_zero,e]
  have s3 : finrank 𝔽 (S) ≤ finrank 𝔽 ((LinearMap.ker (D)).map ψ) + finrank 𝔽 ↥(I₂) := by
    let P : Submodule 𝔽 (S →ₗ[𝔽] 𝔽) := (LinearMap.ker (D)).map ψ
    have t : finrank 𝔽 P + finrank 𝔽 ↥(Submodule.dualCoannihilator P) = finrank 𝔽 (S) :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq P
    have l : (Submodule.dualCoannihilator P).map (S).subtype ≤ I₂ := by
      rintro _ ⟨Y,m,rfl⟩
      refine ⟨Y.2,LinearMap.mem_ker.mpr ?_⟩
      have z (X : Matrix V V 𝔽) : entryForm V X (Y.1 + D Y.1) = 0 := by
        have u : X + D X ∈ LinearMap.ker (D) := LinearMap.mem_ker.mpr (by
          rw [map_add,bracket_twice h,matrix_same])
        have w := (Submodule.mem_dualCoannihilator _).mp m _ ⟨_,u,rfl⟩
        change entryForm V (X + D X) Y.1 = 0 at w
        rw [map_add,LinearMap.add_apply,bracket_form,← map_add] at w
        exact w
      have w : Y.1 + D Y.1 = 0 := by
        ext i j
        have u := z (Matrix.single i j 1)
        rw [form_apply,sum_eq_single i,sum_eq_single j] at u
        · simpa using u
        · intro b _ n; simp [n.symm]
        · simp
        · intro b _ n
          exact sum_eq_zero fun j _ => by simp [n.symm]
        · simp
      change D Y.1 - Y.1 = 0
      have s : D Y.1 - Y.1 = Y.1 + D Y.1 - (Y.1 + Y.1) := by abel
      rw [s,w,matrix_same,sub_zero]
    have k := Submodule.finrank_mono l
    rw [Submodule.finrank_map_subtype_eq] at k
    change finrank 𝔽 (S) ≤ finrank 𝔽 P + _
    omega
  have k1 := Submodule.finrank_mono s1
  have k2 := Submodule.finrank_mono s2
  have k3 := fixed_exact h
  change _ + finrank 𝔽 L = _ at a
  omega

theorem surface_identity (h : G.IsSRGWith 99 14 1 2) :
    finrank (ZMod 2) (paritySpace G) + finrank (ZMod 2) (firstClasses G) =
      253 + finrank (ZMod 2) (secondClasses G) := by
  have a := quotient_dimension (cuts_first h)
  have b := quotient_dimension (perimeters_second h)
  have c := image_dimension (edgeChains G) (perimeter G)
  have d := commuting_exact h
  have e := even_dimension_exact h
  have f := surface_bound h
  change finrank 𝔽 ((edgeChains G).map (perimeter G)) + finrank 𝔽 (firstCocycles G) = _ at c
  rw [← cocycles_balanced h,← parity_even] at d
  rw [cut_dimension h] at a
  rw [edge_dimension h] at c
  unfold firstClasses secondClasses at f ⊢
  omega

end Conway99.Correspondence
