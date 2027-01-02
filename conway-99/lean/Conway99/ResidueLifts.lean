module

public import Conway99.ResidueCircuits

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

noncomputable def residueRationalPair (V : Type*) [Fintype V] :
    (V → ℚ) ≃ₗ[ℚ] Dual ℚ (V → ℚ) := by
  classical
  let L : (V → ℚ) →ₗ[ℚ] Dual ℚ (V → ℚ) :=
    { toFun := fun u =>
        { toFun := fun v => u ⬝ᵥ v
          map_add' := dotProduct_add u
          map_smul' := fun c v => dotProduct_smul c u v }
      map_add' := fun u v => by ext; exact add_dotProduct _ _ _
      map_smul' := fun c u => by ext; exact smul_dotProduct _ _ _ }
  refine LinearEquiv.ofInjectiveOfFinrankEq L ?_ Subspace.dual_finrank_eq.symm
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u e
  funext i
  have t : u ⬝ᵥ Pi.single i 1 = 0 := congrArg (fun f : Dual ℚ (V → ℚ) => f (Pi.single i 1)) e
  rwa [dotProduct_single_one] at t

omit [DecidableEq V] in
lemma residue_lift_pair {L M : Submodule ℚ (V → ℚ)} (a : ∀ x ∈ L, ∀ y ∈ M, x ⬝ᵥ y = 0)
    {u v : V → 𝔽} (p : u ∈ residueLift L) (q : v ∈ residueLift M) : u ⬝ᵥ v = 0 := by
  obtain ⟨x,b,c⟩ := p
  obtain ⟨y,d,e⟩ := q
  have f := a _ b _ d
  have g : (∑ i, x i * y i) = 0 := by
    simp only [dotProduct] at f
    exact_mod_cast f
  have t := congrArg (Int.cast : ℤ → 𝔽) g
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero,c,e] at t
  exact t

omit [DecidableEq V] in
theorem residue_lift_exact (L : Submodule ℚ (V → ℚ)) :
    finrank 𝔽 (residueLift L) = finrank ℚ L := by
  classical
  let M := L.dualAnnihilator.map (residueRationalPair V).symm.toLinearMap
  have a : ∀ x ∈ M, ∀ y ∈ L, x ⬝ᵥ y = 0 := by
    rintro _ ⟨f,m,rfl⟩ y p
    have e := (Submodule.mem_dualAnnihilator f).mp m y p
    have s := congrArg (fun g : Dual ℚ (V → ℚ) => g y)
      ((residueRationalPair V).apply_symm_apply f)
    exact s.trans e
  have b : (residueLift M).map (residueCovector V) ≤ (residueLift L).dualAnnihilator := by
    rintro _ ⟨u,p,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ q => residue_lift_pair a p q
  have c := Submodule.finrank_mono b
  have d := residue_restrict_rank (residueLift M) (residueCovector V)
  rw [residue_covector_ker,inf_bot_eq,finrank_bot,add_zero] at d
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq (residueLift L)
  have f := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [finrank_pi] at e f
  have g : finrank ℚ M = finrank ℚ L.dualAnnihilator :=
    (residueRationalPair V).symm.finrank_map_eq _
  have s := residue_lift_dimension M
  have t := residue_lift_dimension L
  omega

lemma residue_spread_ker : LinearMap.ker (residueSpread G) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro w p
  funext t
  obtain ⟨s,a,b⟩ := mem_image.mp t.2
  have d : (⟨corners G s,mem_image_of_mem _ a⟩ : ↥(residueSites G)) = t := Subtype.ext b
  have f : residueSpread G w s = w ⟨corners G s,mem_image_of_mem _ a⟩ := dite_eq_left a
  exact (congrArg w d).symm.trans (f.symm.trans (congrFun p s))

theorem residue_values_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueValues G) = finrank ℚ (squareSpace G) + 67 := by
  refine le_antisymm ?_ (residue_values_lower h)
  have a : (residueValues G).map (residueSpread G) ≤ residueDual G :=
    Submodule.map_comap_le _ _
  have b := Submodule.finrank_mono a
  have c := residue_restrict_rank (residueValues G) (residueSpread G)
  rw [residue_spread_ker,inf_bot_eq,finrank_bot,add_zero] at c
  rw [c,residueDual,residue_lift_exact,LinearEquiv.finrank_map_eq,dual_square_identity h] at b
  exact b

end Conway99.Correspondence
