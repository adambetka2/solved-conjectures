module

public import Conway99.ResidueSpanRank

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

variable {R W B : Matrix V V 𝔽} {z : V}

local notation "D₇" => residueArcs G

local notation "W₇" => residueWedge (residueOverlap G)
local notation "L₇" => LinearMap.mulRight 𝔽 (PrismRank.seidel G)

local notation "J₇" => residueRestrictions G

def residueExtension (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (squareSpace G × thinEdges G) →ₗ[ℚ] Matrix V V ℚ where
  toFun p := p.1.val + commutator G (edgeSection G p.2.val)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,smul_add,
      RingHom.id_apply]

lemma residue_extension_decompose (h : G.IsSRGWith 99 14 1 2)
    (p : squareSpace G × thinEdges G) :
    residueExtension G p = p.1.val + boundary G (edgeSection G p.2.val) + p.2.val := by
  have t := section_right h (thin_characterization h p.2.property)
  rw [margin_apply] at t
  change p.1.val + commutator G (edgeSection G p.2.val) = _
  rw [sub_eq_iff_eq_add'.mp t,add_assoc]

lemma residue_extension_injective (h : G.IsSRGWith 99 14 1 2) :
    Function.Injective (residueExtension G) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨X,Y⟩ p
  have c := thin_characterization h Y.2
  rw [residue_extension_decompose h] at p
  have u : Opposed G X.val := X.2.1
  have v := boundary_signs h (edgeSection G Y.val)
  have f : Y = 0 := by
    apply Subtype.ext
    ext i j
    by_cases e : G.Adj i j
    · have a : X.val i j + boundary G (edgeSection G Y.val) i j + Y.val i j = 0 :=
        congrArg (fun M => M i j) p
      rwa [u.edge e,v.edge e,zero_add,zero_add] at a
    by_cases n : i = j
    · subst j
      exact c.diag i
    exact c.close.2 n e
  have b : X = 0 := by
    rw [f] at p
    apply Subtype.ext
    simpa only [Submodule.coe_zero,map_zero,add_zero] using
      (show X.val + boundary G (edgeSection G (0 : thinEdges G).val) + (0 : thinEdges G).val = 0 from p)
  exact Prod.ext b f

lemma residue_extension_law (h : G.IsSRGWith 99 14 1 2)
    {Y : Matrix V V ℚ} (p : Y ∈ LinearMap.range (residueExtension G)) :
    Y.IsSymm ∧ (∀ i, Y i i = 0) ∧ shift G Y = 0 ∧
    ∀ ⦃i j k l⦄, circuit G i j k l → Y i k = -Y j l := by
  obtain ⟨⟨X,B⟩,rfl⟩ := p
  have u : Opposed G X.val := X.2.1
  have v := thin_characterization h B.property
  have a : shift G X.val = 0 := X.2.2.2
  have c : residueExtension G (X,B) =
      X.val + boundary G (edgeSection G B.val) + B.val := residue_extension_decompose h _
  change (X.val + commutator G (edgeSection G B.val)).IsSymm ∧ _
  refine ⟨u.symm.add (commutator_symm (section_mem _)),?_,?_,?_⟩
  · intro i
    rw [c,Matrix.add_apply,Matrix.add_apply,u.diag,(boundary_signs h _).diag,v.diag,
      zero_add,zero_add]
  · change shift G (X.val + commutator G (edgeSection G B.val)) = 0
    rw [map_add,a,commutator_shift h (section_mem _) (section_rows h v),zero_add]
  intro i j k l q
  change (X.val + commutator G (edgeSection G B.val)) i k =
    -(X.val + commutator G (edgeSection G B.val)) j l
  rw [Matrix.add_apply,Matrix.add_apply,u.square q,bracket_sign h (section_mem _) q,neg_add]

def residueUnflat (V : Type*) : (V × V → 𝔽) ≃ₗ[𝔽] Matrix V V 𝔽 where
  toFun := fun f => Matrix.of fun i j => f (i,j)
  invFun := fun X i => X i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def residueExtended (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (residueLift ((LinearMap.range (residueExtension G)).map
    (residueFlat V).toLinearMap)).map (residueUnflat V).toLinearMap

theorem residue_extended_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueExtended G) = finrank ℚ (squareSpace G) + 364 := by
  rw [residueExtended,(residueUnflat V).finrank_map_eq,residue_lift_exact,
    (residueFlat V).finrank_map_eq,LinearMap.finrank_range_of_inj (residue_extension_injective h),
    finrank_prod,thin_rank h]

end Conway99.Correspondence
