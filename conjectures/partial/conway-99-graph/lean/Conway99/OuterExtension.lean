module

public import Conway99.OuterLoads

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x y z u v : V} {X B : Matrix V V ℚ}

def outerVanishing (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | ∀ i ∈ outerPoints G T, ∀ j ∈ outerPoints G T, ∀ a ∈ outerPoints G T,
    ∀ b ∈ outerPoints G T, circuit G i a j b → X i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y p q i hi j hj a ha b hb c
    simp [p i hi j hj a ha b hb c, q i hi j hj a ha b hb c]
  smul_mem' := by
    intro r X p i hi j hj a ha b hb c
    simp [p i hi j hj a ha b hb c]

def outerResidual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  periodSpace G ⊓ (edgeShifts G ⊔ outerVanishing G T)

def OuterResidualBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      finrank ℚ (missedPeriods G T) ≤ finrank ℚ (outerResidual G T) + 1

def outerSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Matrix V V ℚ →ₗ[ℚ] (↥(outerFaces G T) → ℚ) where
  toFun Y f := ∑ i ∈ f.val, ∑ j ∈ f.val, if G.Adj i j then Y i j else 0
  map_add' := by
    intro A B
    ext f
    simp [sum_add_distrib, ite_add_zero]
  map_smul' := by
    intro r A
    ext f
    simp [mul_sum]

lemma outer_single (e : G.Adj x y) (f : ↥(outerFaces G T)) :
    outerSum G T (Matrix.single x y 1) f = if x ∈ f.val ∧ y ∈ f.val then 1 else 0 := by
  change (∑ i ∈ f.val, ∑ j ∈ f.val, if G.Adj i j then Matrix.single x y (1 : ℚ) i j else 0) = _
  have s (i j : V) : (if G.Adj i j then Matrix.single x y (1 : ℚ) i j else 0) =
      if i = x then if j = y then 1 else 0 else 0 := by
    simp only [Matrix.single_apply]
    grind
  simp_rw [s]
  simp [ite_and]

lemma outer_perimeter (p : X ∈ missedPeriods G T) :
    ∃ B, ∀ f : ↥(outerFaces G T), outerSum G T B f = surfaceValue f.val X := by
  let L := LinearMap.range (outerSum G T)
  let r (f : ↥(outerFaces G T)) := surfaceValue f.val X
  let z := faceProject L r
  let w := r - z.val
  have a (v : L) : w ⬝ᵥ v.val = 0 := by
    have e := LinearMap.congr_fun ((faceDual L).apply_symm_apply (facePair L r)) v
    change z.val ⬝ᵥ v.val = r ⬝ᵥ v.val at e
    unfold w
    rw [sub_dotProduct,e,sub_self]
  have b : w ∈ outerCycles G T := by
    intro i j ij
    have e := a ⟨outerSum G T (Matrix.single i j 1),⟨_,rfl⟩⟩
    change ∑ f, w f * outerSum G T (Matrix.single i j 1) f = 0 at e
    simpa [outer_single ij,mul_ite,← sum_filter] using e
  have c : w ⬝ᵥ r = 0 := (missed_period_iff.mp p).2 ⟨w,b⟩
  have d : w ⬝ᵥ w = 0 := by
    change w ⬝ᵥ (r - z.val) = 0
    rw [dotProduct_sub,c,a z,sub_zero]
  have t : ∑ f, w f ^ 2 = 0 := by simpa only [dotProduct,sq] using d
  have k : w = 0 := by
    ext f
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).mp t f
      (mem_univ f))
  obtain ⟨B,hB⟩ := z.property
  exact ⟨B,fun f => congrFun (hB.trans (sub_eq_zero.mp k).symm) f⟩

def symEdge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℚ) :=
  (2 : ℚ) • edgeHalf G B

omit [Fintype V] [DecidableEq V] in
lemma symEdge_apply (e : G.Adj x y) : symEdge G B x y = B x y + B y x := by
  rw [symEdge,Matrix.smul_apply,half_edge B e,smul_eq_mul]
  ring

lemma perimeter_triangle (h : G.IsSRGWith 99 14 1 2) (p : X ∈ missedPeriods G T)
    (s : ∀ f : ↥(outerFaces G T), outerSum G T B f = surfaceValue f.val X)
    (hx : x ∈ outerPoints G T) (hy : y ∈ outerPoints G T) (hz : z ∈ outerPoints G T)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    symEdge G B x y + symEdge G B y z + symEdge G B z x = 0 := by
  have c := (s ⟨_,outer_triangle hx hy hz xy xz yz⟩).trans (surface_triangle_value h p.1 xy xz yz)
  simp [outerSum,xy,xz,yz,xy.ne,xz.ne,yz.ne,xy.symm,xz.symm,yz.symm] at c
  rw [symEdge_apply xy,symEdge_apply yz,symEdge_apply xz.symm]
  linarith

lemma perimeter_square (h : G.IsSRGWith 99 14 1 2) (p : X ∈ missedPeriods G T)
    (s : ∀ f : ↥(outerFaces G T), outerSum G T B f = surfaceValue f.val X)
    (hx : x ∈ outerPoints G T) (hy : y ∈ outerPoints G T) (hz : z ∈ outerPoints G T)
    (hu : u ∈ outerPoints G T) (q : circuit G x y z u) :
    symEdge G B x y + symEdge G B y z + symEdge G B z u + symEdge G B u x = X x z := by
  have d := surface_square_value h p.1 q
  have a := q.missing h
  have b := q.rot.missing h
  have a' : ¬ G.Adj z x := fun e => a e.symm
  have b' : ¬ G.Adj u y := fun e => b e.symm
  obtain ⟨xz,yu,xy,yz,zu,ux⟩ := q
  have m : {x,y,z,u} ∈ outerFaces G T := by
    rw [show ({x,y,z,u} : Finset V) = {x,z,y,u} by ext; simp; tauto]
    exact outer_square h hx hy hu hz xy ux.symm yz.symm zu yu xz
  have c := (s ⟨_,m⟩).trans d
  simp [outerSum,xy,yz,zu,ux,xy.symm,yz.symm,zu.symm,ux.symm,xy.ne,yz.ne,zu.ne,ux.ne.symm,
    xz,yu,a,b,a',b'] at c
  rw [symEdge_apply xy,symEdge_apply yz,symEdge_apply zu,symEdge_apply ux]
  linarith

def partialEdge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (B : Matrix V V ℚ) : Matrix V V ℚ :=
  Matrix.of fun i j => if i ∈ outerPoints G T ∧ j ∈ outerPoints G T then B i j else 0

noncomputable def fillEdge (h : G.IsSRGWith 99 14 1 2) (T : Finset V)
    (B : Matrix V V ℚ) : Matrix V V ℚ :=
  Matrix.of fun i j => if mate h i j ∈ outerPoints G T then partialEdge G T B i j else
    (3/2 : ℚ) * partialEdge G T B i j

lemma fill_half (h : G.IsSRGWith 99 14 1 2) (T : Finset V) (b : B.IsSymm)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    edgeHalf G (fillEdge h T B) x y =
      if z ∈ outerPoints G T then partialEdge G T B x y else (3/2 : ℚ) * partialEdge G T B x y := by
  rw [half_edge _ xy]
  have e : partialEdge G T B y x = partialEdge G T B x y := by
    simp [partialEdge,and_comm, b.apply x y]
  simp only [fillEdge,of_apply,mate_eq h xy xz yz,mate_eq h xy.symm yz xz,e]
  ring

lemma trim_fill (h : G.IsSRGWith 99 14 1 2) (b : B.IsSymm)
    (c : ∀ i ∈ outerPoints G T, ∀ j ∈ outerPoints G T, ∀ k ∈ outerPoints G T,
      G.Adj i j → G.Adj i k → G.Adj j k → B i j + B j k + B k i = 0)
    (hx : x ∈ outerPoints G T) (hy : y ∈ outerPoints G T) (xy : G.Adj x y) :
    trim G (fillEdge h T B) x y = B x y := by
  obtain ⟨z,xz,yz,_⟩ := one_parent h xy
  rw [trim_apply h _ xy xz yz,fill_half h T b xy xz yz,fill_half h T b yz xy.symm xz.symm,
    fill_half h T b xz xy yz.symm]
  by_cases hz : z ∈ outerPoints G T
  · have a := c x hx y hy z hz xy xz yz
    simp [partialEdge,hx,hy,hz]
    linarith [b.apply x z]
  simp [partialEdge,hx,hy,hz]
  ring

lemma exterior_representative (h : G.IsSRGWith 99 14 1 2) (p : X ∈ missedPeriods G T) :
    ∃ B ∈ triangleEdges G, X - shift G B ∈ outerVanishing G T := by
  obtain ⟨B,hB⟩ := outer_perimeter p
  let W := symEdge G B
  let C := trim G (fillEdge h T W)
  have s : W.IsSymm := (half_symm _).smul _
  have t : ∀ i ∈ outerPoints G T, ∀ j ∈ outerPoints G T, ∀ k ∈ outerPoints G T,
      G.Adj i j → G.Adj i k → G.Adj j k → W i j + W j k + W k i = 0 :=
    fun _ hi _ hj _ hk => perimeter_triangle h p hB hi hj hk
  have c : C ∈ triangleEdges G :=
    ⟨trim_symm _,fun _ _ m => trim_off _ m,fun _ _ _ => trim_triangle h _⟩
  have e : C ∈ closeSpace G := ⟨c.1,fun _ _ _ a => c.2.1 a⟩
  refine ⟨C,c,?_⟩
  intro i hi j hj a ha b hb q
  have y := perimeter_square h p hB hi ha hj hb q
  rw [Matrix.sub_apply,shift_square h e q]
  obtain ⟨_,_,u,v,w,r⟩ := q
  unfold C
  rw [trim_fill h s t hi ha u,trim_fill h s t ha hj v,trim_fill h s t hj hb w,
    trim_fill h s t hb hi r]
  exact sub_eq_zero.mpr y.symm

lemma shift_outer_change (h : G.IsSRGWith 99 14 1 2) :
    (outerChanges G T).map (shift G) ≤ outerVanishing G T := by
  rintro _ ⟨B,m,rfl⟩ i hi j hj a ha b hb q
  have e : B ∈ closeSpace G := ⟨m.1.1,fun _ _ _ a => m.1.2.1 a⟩
  rw [shift_square h e q, m.2 i hi a ha,m.2 a ha j hj,m.2 j hj b hb,m.2 b hb i hi]
  norm_num

lemma thin_triangle_le (h : G.IsSRGWith 99 14 1 2) : thinEdges G ≤ triangleEdges G := by
  intro B m
  have r := thin_characterization h m
  refine ⟨r.close.1,?_,r.triangle⟩
  intro i j e
  by_cases a : i = j
  · subst j; exact r.diag i
  exact r.close.2 a e

lemma restriction_loss {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    {S R : Submodule ℚ U} (a : S ≤ R) (f : Module.End ℚ U) (P K : Submodule ℚ U) :
    finrank ℚ ↥(P ⊓ (R.map f ⊔ K)) + finrank ℚ S ≤
      finrank ℚ ↥(P ⊓ (S.map f ⊔ K)) + finrank ℚ R := by
  have b := restrict_rank R f
  have c := restrict_rank S f
  have d := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) a)
  rw [inf_comm (LinearMap.ker f) S, inf_comm (LinearMap.ker f) R] at d
  have e : S.map f ≤ R.map f := Submodule.map_mono a
  have i := Submodule.finrank_mono (inf_le_inf_right K e)
  have sj : P ⊔ (S.map f ⊔ K) ≤ P ⊔ (R.map f ⊔ K) := sup_le_sup le_rfl (sup_le_sup e le_rfl)
  have j := Submodule.finrank_mono sj
  have p := Submodule.finrank_sup_add_finrank_inf_eq (R.map f) K
  have q := Submodule.finrank_sup_add_finrank_inf_eq (S.map f) K
  have x := Submodule.finrank_sup_add_finrank_inf_eq P (R.map f ⊔ K)
  have y := Submodule.finrank_sup_add_finrank_inf_eq P (S.map f ⊔ K)
  omega

theorem outer_residual_bound : OuterResidualBound := by
  intro V _ _ G _ h T t
  let S := thinEdges G ⊔ outerChanges G T
  let R := triangleEdges G
  let P := periodSpace G
  let K := outerVanishing G T
  have a : S ≤ R := sup_le (thin_triangle_le h) (fun _ m => m.1)
  have b : missedPeriods G T ≤ P ⊓ (R.map (shift G) ⊔ K) := by
    intro X p
    obtain ⟨B,m,q⟩ := exterior_representative h p
    refine ⟨p.1,Submodule.mem_sup.mpr ⟨_,⟨B,m,rfl⟩,_,q,?_⟩⟩
    abel
  have c : P ⊓ (S.map (shift G) ⊔ K) ≤ outerResidual G T := by
    unfold S
    rw [Submodule.map_sup]
    exact inf_le_inf le_rfl (sup_le (sup_le le_sup_left
      ((shift_outer_change h).trans le_sup_right)) le_sup_right)
  have r : finrank ℚ R ≤ finrank ℚ S + 1 := outer_extension_bound h T t
  have e := restriction_loss a (shift G) P K
  have i := Submodule.finrank_mono b
  have j := Submodule.finrank_mono c
  omega

theorem residual_square_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤ 399 + finrank ℚ (outerResidual G T) := by
  have a := outer_square_bound h t
  have b := outer_residual_bound h T t
  omega

def supportedDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  centeredDual G ⊓ outerVanishing G T

def supportedShifts (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  edgeShifts G ⊓ outerVanishing G T

lemma period_shift_disjoint : periodSpace G ⊓ edgeShifts G = ⊥ := by
  refine bot_unique fun X p => (Submodule.mem_bot ℚ).mpr ?_
  apply eq_zero_of_trace_squares
  rw [(show X.IsSymm from p.1.1.1.1).eq]
  exact LinearMap.congr_fun (show pairing (edgeShifts G) X = 0 from p.1.2) ⟨X,p.2⟩

lemma centered_splitting (h : G.IsSRGWith 99 14 1 2) :
    periodSpace G ⊔ edgeShifts G = centeredDual G := by
  have a := (edge_shifts_radical h).trans (radical_centered_dual h)
  have p := trace_complement_dim a (show centeredDual G ≤ symSpace V from
    fun _ m => m.1.1)
  have k := Submodule.finrank_sup_add_finrank_inf_eq (periodSpace G) (edgeShifts G)
  rw [period_shift_disjoint,finrank_bot] at k
  apply Submodule.eq_of_le_of_finrank_le (show periodSpace G ⊔ edgeShifts G ≤ centeredDual G from
    sup_le inf_le_left a)
  change finrank ℚ (periodSpace G) + _ = _ at p
  omega

theorem outer_residual_rank (h : G.IsSRGWith 99 14 1 2) (T : Finset V) :
    finrank ℚ (outerResidual G T) + finrank ℚ (supportedShifts G T) =
      finrank ℚ (supportedDual G T) := by
  let E := edgeShifts G
  let P := periodSpace G
  let C := centeredDual G
  let K := outerVanishing G T
  have a : E ≤ C := (edge_shifts_radical h).trans (radical_centered_dual h)
  have r : E ⊔ (P ⊓ (E ⊔ K)) = E ⊔ (K ⊓ C) := by
    rw [← sup_inf_assoc_of_le P (show E ≤ E ⊔ K from le_sup_left),
      ← sup_inf_assoc_of_le K a,sup_comm E P,show P ⊔ E = C from centered_splitting h,inf_comm]
  have z : E ⊓ (P ⊓ (E ⊔ K)) = ⊥ := by
    rw [← inf_assoc,inf_comm E P,show P ⊓ E = ⊥ from period_shift_disjoint,bot_inf_eq]
  have j := Submodule.finrank_sup_add_finrank_inf_eq E (P ⊓ (E ⊔ K))
  have b := Submodule.finrank_sup_add_finrank_inf_eq E (K ⊓ C)
  rw [r,z,finrank_bot] at j
  rw [inf_comm K C,← inf_assoc E C K,inf_eq_left.mpr a] at b
  change finrank ℚ ↥(P ⊓ (E ⊔ K)) + finrank ℚ ↥(E ⊓ K) = finrank ℚ ↥(C ⊓ K)
  rw [inf_comm K C] at j
  omega

theorem supported_square_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) + finrank ℚ (supportedShifts G T) ≤
      399 + finrank ℚ (supportedDual G T) := by
  have a := residual_square_bound h t
  have b := outer_residual_rank h T
  omega

theorem supported_square_four_hundred (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : finrank ℚ (supportedDual G T) ≤
      finrank ℚ (supportedShifts G T) + finrank ℚ (edgeKernel G) + 1) :
    finrank ℚ (squareSpace G) ≤ 400 := by
  have a := supported_square_bound h t
  omega

end Conway99.Correspondence
