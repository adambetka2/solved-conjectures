module

public import Conway99.BalancedIndependence
public import Conway99.GridTests

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V

variable {S : Finset V}

def farNegative (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  negativeTests G ⊓ LinearMap.ker (closeProjection G)

def gridAnnihilator (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  LinearMap.ker (pairing (Submodule.span ℚ (witness G '' (Diagonal.grids G : Set (Finset V)))))

def screenedNegative (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  negativeTests G ⊓ gridAnnihilator G

lemma annihilator_iff : X ∈ gridAnnihilator G ↔
    ∀ S ∈ Diagonal.grids G, (witness G S * X).trace = 0 := by
  constructor
  · intro p T t
    rw [trace_mul_comm]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp p)
      ⟨_,Submodule.subset_span ⟨T,t,rfl⟩⟩
  intro p
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨Y,y⟩
  change (X * Y).trace = 0
  induction y using Submodule.span_induction with
  | mem Z m =>
    obtain ⟨T,t,rfl⟩ := m
    rw [trace_mul_comm,p T t]
  | zero => rw [Matrix.mul_zero,trace_zero]
  | add B C _ _ a b => rw [Matrix.mul_add,trace_add,a,b,add_zero]
  | smul c B _ a => rw [Matrix.mul_smul,trace_smul,a,smul_zero]

lemma witness_restriction (d : ∀ i, X i i = 0) (e : ∀ ⦃i j⦄, G.Adj i j → X i j = 0)
    (s : X.IsSymm) (r : X * J = 0) :
    (witness G S * X).trace = 2079 * (gridMatrix S * X).trace := by
  let Z := (2079 : ℚ) • gridMatrix S + (1232 : ℚ) • sideMatrix S - (233 : ℚ) • J
  have b : (sideMatrix S).IsSymm := by
    ext i j
    simp [sideMatrix,add_comm]
  have z : Z.IsSymm :=
    ((grid_symm S).smul _ |>.add (b.smul _)).sub ((show (onesMatrix V).IsSymm from onesMatrix_transpose).smul _)
  have f : witness G S - Z ∈ closeSpace G := by
    refine ⟨(witness_symm G S).sub z,fun i j n a => ?_⟩
    simp only [Z,Matrix.sub_apply,witness,Matrix.of_apply,ite_eq_right n,ite_eq_right a,
      Matrix.smul_apply,smul_eq_mul,gridMatrix,sideMatrix,onesMatrix,Matrix.add_apply]
    ring
  have t := vanishing_pair d e f
  rw [trace_mul_comm,Matrix.sub_mul,trace_sub,sub_eq_zero] at t
  rw [t]
  unfold Z
  rw [Matrix.sub_mul,Matrix.add_mul,trace_sub,trace_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,trace_smul,trace_smul,trace_smul,side_trace s r,
    trace_mul_comm (onesMatrix V),r,trace_zero,smul_zero,smul_zero,add_zero,sub_zero,smul_eq_mul]

theorem extended_annihilator (h : G.IsSRGWith 99 14 1 2) :
    extendedTests G ≤ gridAnnihilator G := by
  refine sup_le (fun _ p => annihilator_iff.mpr fun _ t => witness_tests h t p) ?_
  rintro _ ⟨X,p,rfl⟩
  have y : Balanced G X := p
  have s := y.toOpposed
  have r := s.balanced h y.edge_sum
  have a : L X * J = 0 := by
    rw [shift_apply,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,r,
      adjMatrix_mul_ones h,Matrix.mul_smul,r,smul_zero,Matrix.mul_zero,zero_add,zero_add]
  refine annihilator_iff.mpr ?_
  intro T t
  rw [witness_restriction s.shift_diag (fun _ _ => s.shift_edge h) (shift_symm s.symm) a,
    ← shift_pairing,grid_shift h t,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
    grid_opposed h t s,side_trace s.symm r,smul_zero,add_zero,mul_zero]

theorem far_screened (h : G.IsSRGWith 99 14 1 2) : farNegative G ≤ screenedNegative G := by
  intro X p
  have s : X.IsSymm := p.1.1.1.1
  obtain ⟨d,a⟩ := (close_zero_iff s).mp p.2
  have r := negative_center h p.1.1
  refine ⟨p.1,annihilator_iff.mpr ?_⟩
  intro T t
  have v := shift_pairing (G := G) (gridMatrix T) X
  rw [grid_shift h t,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,side_trace s r,
    negative_shift p.1.1,Matrix.mul_smul,trace_smul,smul_eq_mul,smul_eq_mul] at v
  rw [witness_restriction d a s r]
  linarith
def squareTests (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (pairing (signs G ⊔ mixed G))

lemma grids_test (h : G.IsSRGWith 99 14 1 2) (c : Diagonal.grids G → ℚ) :
    gridCombination G c ∈ squareTests G := by
  have t : gridCombination G c ∈ gridSpan G := by
    rw [gridCombination,Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_,T.property,rfl⟩)
  refine ⟨grid_tests_symm (G := G) (Submodule.mem_sup_right t),LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Z,z⟩
  change (gridCombination G c * Z).trace = 0
  rw [trace_mul_comm,grid_perpendicular h z t]

lemma grid_unobserved (h : G.IsSRGWith 99 14 1 2) (c : Diagonal.grids G → ℚ)
    (q : gridCombination G c ∈ gridAnnihilator G) (T : Diagonal.grids G) :
    11 * (((Int.castRingHom ℚ).mapMatrix (overlaps G)).mulVec c) T = 9 * ∑ S, c S := by
  have a := annihilator_iff.mp q _ T.property
  simp only [gridCombination,Fintype.linearCombination_apply,Matrix.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,witness_overlap h T,smul_eq_mul] at a
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    Int.coe_castRingHom,mul_sum]
  rw [← sub_eq_zero,← sum_sub_distrib]
  calc
    _ = (-1/252 : ℚ) * ∑ S, c S * (2268 - 2772 * ((overlaps G T S : ℤ) : ℚ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [a,mul_zero]

theorem grid_detection_rank (h : G.IsSRGWith 99 14 1 2) :
    (Diagonal.grids G).card ≤
      Module.finrank ℚ ((squareTests G).map (gridAnnihilator G).mkQ) + 1 := by
  let T := gridAnnihilator G
  let S := (squareTests G).map T.mkQ
  let f := (T.mkQ.comp (gridCombination G)).codRestrict S
    (fun c => Submodule.mem_map_of_mem (grids_test h c))
  let σ : (Diagonal.grids G → ℚ) →ₗ[ℚ] ℚ := ∑ U, LinearMap.proj U
  have i : Function.Injective ⇑(f.prod σ) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c p
    have e : σ c = 0 := congrArg Prod.snd p
    have z : ∑ U, c U = 0 := by simpa [σ] using e
    have v : f c = 0 := congrArg Prod.fst p
    have y : gridCombination G c ∈ T := (Submodule.Quotient.mk_eq_zero T).mp
      (congrArg Subtype.val v)
    have d : ((Int.castRingHom ℚ).mapMatrix (overlaps G)).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr (overlaps_det G)
    apply Matrix.eq_zero_of_mulVec_eq_zero d
    funext U
    have t := grid_unobserved h c y U
    rw [z,mul_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have a := LinearMap.finrank_le_finrank_of_injective i
  rwa [Module.finrank_prod,Module.finrank_self,Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at a

lemma screened_sum (h : G.IsSRGWith 99 14 1 2) :
    screenedNegative G ⊔ extendedTests G ≤ squareTests G ⊓ gridAnnihilator G := by
  refine sup_le ?_ ?_
  · intro X p
    refine ⟨⟨p.1.1.1.1,LinearMap.mem_ker.mpr ?_⟩,p.2⟩
    exact LinearMap.ext (fun Y => negative_pair h p.1.1 Y.2)
  intro X p
  refine ⟨⟨extended_tests_symm p,LinearMap.mem_ker.mpr ?_⟩,extended_annihilator h p⟩
  exact LinearMap.ext (fun Y => orthogonal_tests h p Y.2)

theorem grid_independence (h : G.IsSRGWith 99 14 1 2) :
    (Diagonal.grids G).card + Module.finrank ℚ (screenedNegative G) +
      Module.finrank ℚ (periodRadical G) ≤ Module.finrank ℚ (periodSpace G) + 1 := by
  have i : screenedNegative G ⊓ extendedTests G = ⊥ := by
    refine bot_unique ?_
    exact le_trans (inf_le_inf_right _ (show screenedNegative G ≤ negativeTests G from inf_le_left))
      (negative_disjoint h).le
  have t := Submodule.finrank_mono (screened_sum h)
  have f := Submodule.finrank_sup_add_finrank_inf_eq (screenedNegative G) (extendedTests G)
  rw [i,finrank_bot,extended_rank h] at f
  have d := restrict_rank (squareTests G) (gridAnnihilator G).mkQ
  rw [Submodule.ker_mkQ] at d
  have a := grid_detection_rank h
  have b := trace_complement_dim (square_symm (G := G)) le_rfl
  rw [sym_dimension h] at b
  have c := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [signs_dimension h,mixed_dimension h] at c
  have r := period_rank h
  have e := tests_dimension h
  unfold squareSpace at r
  unfold squareTests at a d t
  omega

theorem grid_paired_lower (h : G.IsSRGWith 99 14 1 2) :
    44 + (Diagonal.grids G).card + Module.finrank ℚ (farNegative G) +
      2 * Module.finrank ℚ (pairedModes G) + Module.finrank ℚ (silent G) ≤
        Module.finrank ℚ (balancedSpace G) := by
  have a := grid_independence h
  have f := Submodule.finrank_mono (far_screened h)
  have b := balanced_periods h
  have c := commuting_residual h
  have d := period_rank h
  have k := turned_kernel h
  rw [paired_rank h]
  omega

end Conway99.Correspondence
