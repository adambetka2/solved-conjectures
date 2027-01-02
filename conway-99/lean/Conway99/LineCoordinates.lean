module

public import Conway99.BranchProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {a b c d e f x : W} {B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ}
  {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {K : Submodule ℚ W → Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}

def lineSide (a b : W) : Submodule ℚ W :=
  Submodule.span ℚ {a} ⊔ Submodule.span ℚ {b}

def lineFour (a b c d : W) : Submodule ℚ W := lineSide a b ⊔ lineSide c d

def lineFive (a b c d e : W) : Submodule ℚ W := lineFour a b c d ⊔ Submodule.span ℚ {e}

def lineSix (a b c d e f : W) : Submodule ℚ W := lineFive a b c d e ⊔ Submodule.span ℚ {f}

lemma lineSide_left : a ∈ lineSide a b :=
  Submodule.mem_sup_left (Submodule.subset_span (by simp))

lemma lineSide_right : b ∈ lineSide a b :=
  Submodule.mem_sup_right (Submodule.subset_span (by simp))

lemma lineSide_add (a b : W) (p q : ℚ) : p • a + q • b ∈ lineSide a b :=
  Submodule.add_mem _ (Submodule.smul_mem _ p lineSide_left)
    (Submodule.smul_mem _ q lineSide_right)

lemma lineSide_coords (m : x ∈ lineSide a b) : ∃ p q : ℚ, p • a + q • b = x := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨p,q,rfl⟩

lemma lineFour_coords (m : x ∈ lineFour a b c d) :
    ∃ p q r t : ℚ, p • a + q • b + r • c + t • d = x := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨p,q,rfl⟩ := lineSide_coords hu
  obtain ⟨r,t,rfl⟩ := lineSide_coords hw
  exact ⟨p,q,r,t,add_assoc _ _ _⟩

lemma lineFive_coords (m : x ∈ lineFive a b c d e) :
    ∃ p q r t u : ℚ, p • a + q • b + r • c + t • d + u • e = x := by
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨p,q,r,t,rfl⟩ := lineFour_coords hy
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨p,q,r,t,u,rfl⟩

lemma lineSix_coords (m : x ∈ lineSix a b c d e f) :
    ∃ p q r t u v : ℚ, p • a + q • b + r • c + t • d + u • e + v • f = x := by
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨p,q,r,t,u,rfl⟩ := lineFive_coords hy
  obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨p,q,r,t,u,v,rfl⟩

noncomputable def lineChord (a b : W) : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.applyₗ b).comp (LinearMap.applyₗ a)

abbrev ChordsFour := ℚ × ℚ × ℚ
abbrev ChordsFive := ChordsFour × ℚ × ℚ
abbrev ChordsPath := ChordsFive × ℚ
abbrev ChordsSix := ChordsPath × ChordsFour

noncomputable def lineReadFour (a b c d : W) : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] ChordsFour :=
  (lineChord a c).prod ((lineChord a d).prod (lineChord b d))

noncomputable def lineReadFive (a b c d e : W) : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] ChordsFive :=
  (lineReadFour a b c d).prod ((lineChord b e).prod (lineChord c e))

noncomputable def lineReadPath (a b c d e : W) : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] ChordsPath :=
  (lineReadFive a b c d e).prod (lineChord a e)

noncomputable def lineReadSix (a b c d e f : W) : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] ChordsSix :=
  (lineReadPath a b c d e).prod ((lineChord b f).prod ((lineChord c f).prod (lineChord d f)))

lemma lineSide_values (sym : ∀ x y, B x y = B y x)
    (z : ∀ x ∈ lineSide a b, B x x = 0) : B a a = 0 ∧ B a b = 0 ∧ B b b = 0 :=
  ⟨z a lineSide_left,branch_polar sym z lineSide_left lineSide_right,z b lineSide_right⟩

lemma line_eval_step (sym : ∀ x y, B x y = B y x) (x y : W) (p : ℚ) (z : B y y = 0) :
    B (x + p • y) (x + p • y) = B x x + 2 * p * B x y := by
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,sym y x,z]
  ring

lemma line_eval_four (sym : ∀ x y, B x y = B y x)
    (ab : ∀ x ∈ lineSide a b, B x x = 0)
    (bc : ∀ x ∈ lineSide b c, B x x = 0)
    (cd : ∀ x ∈ lineSide c d, B x x = 0) (p q r t : ℚ) :
    let y := p • a + q • b + r • c + t • d
    B y y = 2 * (p*r*B a c + p*t*B a d + q*t*B b d) := by
  obtain ⟨_,zbc,zc⟩ := lineSide_values sym bc
  obtain ⟨_,zcd,zd⟩ := lineSide_values sym cd
  dsimp only
  rw [line_eval_step sym _ d t zd,line_eval_step sym _ c r zc,ab _ (lineSide_add a b p q)]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,zbc,zcd]
  ring

lemma line_eval_five (sym : ∀ x y, B x y = B y x)
    (ab : ∀ x ∈ lineSide a b, B x x = 0)
    (bc : ∀ x ∈ lineSide b c, B x x = 0)
    (cd : ∀ x ∈ lineSide c d, B x x = 0)
    (de : ∀ x ∈ lineSide d e, B x x = 0) (p q r t u : ℚ) :
    let y := p • a + q • b + r • c + t • d + u • e
    B y y = 2 * (p*r*B a c + p*t*B a d + q*t*B b d + q*u*B b e + r*u*B c e + p*u*B a e) := by
  obtain ⟨_,zde,ze⟩ := lineSide_values sym de
  dsimp only
  rw [line_eval_step sym _ e u ze,line_eval_four sym ab bc cd]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,zde]
  ring

lemma line_eval_six (sym : ∀ x y, B x y = B y x)
    (ab : ∀ x ∈ lineSide a b, B x x = 0)
    (bc : ∀ x ∈ lineSide b c, B x x = 0)
    (cd : ∀ x ∈ lineSide c d, B x x = 0)
    (de : ∀ x ∈ lineSide d e, B x x = 0)
    (ef : ∀ x ∈ lineSide e f, B x x = 0)
    (fa : ∀ x ∈ lineSide f a, B x x = 0) (p q r t u v : ℚ) :
    let y := p • a + q • b + r • c + t • d + u • e + v • f
    B y y = 2 * (p*r*B a c + p*t*B a d + q*t*B b d + q*u*B b e + r*u*B c e + p*u*B a e +
      q*v*B b f + r*v*B c f + t*v*B d f) := by
  obtain ⟨_,zef,zf⟩ := lineSide_values sym ef
  have zaf := branch_polar sym fa lineSide_right lineSide_left
  dsimp only
  rw [line_eval_step sym _ f v zf,line_eval_five sym ab bc cd de]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,zef,zaf]
  ring

lemma line_path_three {p q r : ℚ} (pr : p*r = 0) :
    p • a + q • b + r • c ∈ lineSide a b ∨ p • a + q • b + r • c ∈ lineSide b c := by
  rcases mul_eq_zero.mp pr with z|z
  · right
    rw [z,zero_smul,zero_add]
    exact lineSide_add _ _ _ _
  left
  rw [z,zero_smul,add_zero]
  exact lineSide_add _ _ _ _

lemma line_path_four {p q r t : ℚ} (pr : p*r = 0) (pt : p*t = 0) (qt : q*t = 0) :
    let y := p • a + q • b + r • c + t • d
    y ∈ lineSide a b ∨ y ∈ lineSide b c ∨ y ∈ lineSide c d := by
  dsimp only
  by_cases z : p = 0
  · right
    rw [z,zero_smul,zero_add]
    exact line_path_three qt
  left
  rw [(mul_eq_zero.mp pr).resolve_left z,(mul_eq_zero.mp pt).resolve_left z,
    zero_smul,zero_smul,add_zero,add_zero]
  exact lineSide_add _ _ _ _

lemma line_path_five {p q r t u : ℚ} (pr : p*r = 0) (pt : p*t = 0)
    (pu : p*u = 0) (qt : q*t = 0) (qu : q*u = 0) (ru : r*u = 0) :
    let y := p • a + q • b + r • c + t • d + u • e
    y ∈ lineSide a b ∨ y ∈ lineSide b c ∨ y ∈ lineSide c d ∨ y ∈ lineSide d e := by
  dsimp only
  by_cases z : p = 0
  · right
    rw [z,zero_smul,zero_add]
    exact line_path_four qt qu ru
  left
  rw [(mul_eq_zero.mp pr).resolve_left z,(mul_eq_zero.mp pt).resolve_left z,
    (mul_eq_zero.mp pu).resolve_left z,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero]
  exact lineSide_add _ _ _ _

variable [Module.Finite ℚ W] {Z : Type*} [AddCommGroup Z] [Module ℚ Z] [Module.Finite ℚ Z]
  {T : Submodule ℚ W}
  (km : ∀ T B, B ∈ K T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0)
  (sym : ∀ B ∈ Q, ∀ x y, B x y = B y x) (size : finrank ℚ Q = 9)

omit [Module.Finite ℚ Z] in
include km sym size in
lemma line_read_bound (r : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Z)
    (det : ∀ B ∈ Q, r B = 0 → ∀ x ∈ T, B x x = 0) :
    9 ≤ finrank ℚ (Q.map r) + finrank ℚ (K T) := by
  have l : Q ⊓ LinearMap.ker r ≤ K T := by
    intro B h
    exact (km T B).mpr ⟨h.1,fun _ u _ v => branch_polar (sym B h.1) (det B h.1 h.2) u v⟩
  have d := Submodule.finrank_mono l
  have e := restrict_rank Q r
  omega

include km sym size in
lemma line_read_full (r : (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) →ₗ[ℚ] Z)
    (det : ∀ B ∈ Q, r B = 0 → ∀ x ∈ T, B x x = 0)
    (cap : finrank ℚ Z + finrank ℚ (K T) ≤ 9) :
    finrank ℚ Z + finrank ℚ (K T) = 9 ∧ ∀ z, ∃ B ∈ Q, r B = z := by
  have u := line_read_bound km sym size r det
  have l := (Q.map r).finrank_le
  have e : Q.map r = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  exact ⟨by omega,fun z => Submodule.mem_map.mp (show z ∈ Q.map r by rw [e]; trivial)⟩

end Conway99.Correspondence
