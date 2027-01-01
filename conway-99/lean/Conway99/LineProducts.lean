module

public import Conway99.LineCoordinates

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {a b c d e f x : W} {B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ}
  {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {K : Submodule ℚ W → Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}

variable [Module.Finite ℚ W]
  (km : ∀ T B, B ∈ K T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0)
  (sym : ∀ B ∈ Q, ∀ x y, B x y = B y x) (size : finrank ℚ Q = 9)
  (k4 : ∀ T, lineSide a b ≤ T → finrank ℚ T = 4 → finrank ℚ (K T) ≤ 7)
  (k5 : ∀ T, lineSide a b ≤ T → finrank ℚ T = 5 → finrank ℚ (K T) ≤ 4)
  (k6 : ∀ T, lineSide a b ≤ T → finrank ℚ T = 6 → finrank ℚ (K T) = 0)
  (four : finrank ℚ (lineFour a b c d) = 4)
  (out : e ∉ lineSide b c ⊔ Submodule.span ℚ {d})
  (far : e ∉ lineSide a b ⊔ Submodule.span ℚ {d})
  (left : f ∉ lineSide a b ⊔ Submodule.span ℚ {e})
  (right : f ∉ lineSide d e ⊔ Submodule.span ℚ {a})
  (ab : ∀ B ∈ Q, ∀ x ∈ lineSide a b, B x x = 0)
  (bc : ∀ B ∈ Q, ∀ x ∈ lineSide b c, B x x = 0)
  (cd : ∀ B ∈ Q, ∀ x ∈ lineSide c d, B x x = 0)
  (de : ∀ B ∈ Q, ∀ x ∈ lineSide d e, B x x = 0)
  (ea : ∀ B ∈ Q, ∀ x ∈ lineSide e a, B x x = 0)
  (ef : ∀ B ∈ Q, ∀ x ∈ lineSide e f, B x x = 0)
  (fa : ∀ B ∈ Q, ∀ x ∈ lineSide f a, B x x = 0)

include km sym size k4 four out far ab bc cd de in
lemma line_five_span : finrank ℚ (lineFive a b c d e) = 5 := by
  apply branch_expand four
  intro m
  obtain ⟨p,q,r,t,eq⟩ := lineFour_coords m
  have pn : p ≠ 0 := by
    intro z
    apply out
    rw [← eq,z,zero_smul,zero_add]
    exact Submodule.mem_sup.mpr ⟨_,lineSide_add b c q r,_,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,rfl⟩
  have rn : r ≠ 0 := by
    intro z
    apply far
    rw [← eq,z,zero_smul,add_zero]
    exact Submodule.mem_sup.mpr ⟨_,lineSide_add a b p q,_,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,rfl⟩
  have det : ∀ B ∈ Q, lineChord b d B = 0 → ∀ x ∈ lineFour a b c d, B x x = 0 := by
    intro B h z x mx
    change B b d = 0 at z
    obtain ⟨_,zcd,zd⟩ := lineSide_values (sym B h) (cd B h)
    have y := branch_polar (sym B h) (de B h) lineSide_right lineSide_left
    rw [← eq] at y
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      z,zcd,zd,mul_zero,add_zero] at y
    have ad := (mul_eq_zero.mp y).resolve_left pn
    have ee := de B h e lineSide_right
    rw [← eq,line_eval_four (sym B h) (ab B h) (bc B h) (cd B h)] at ee
    simp only [ad,z,mul_zero,add_zero] at ee
    have ac := (mul_eq_zero.mp ((mul_eq_zero.mp ee).resolve_left (by norm_num))).resolve_left
      (mul_ne_zero pn rn)
    obtain ⟨i,j,k,l,rfl⟩ := lineFour_coords mx
    rw [line_eval_four (sym B h) (ab B h) (bc B h) (cd B h)]
    simp [ac,ad,z]
  have v := line_read_bound km sym size _ det
  have u := (Q.map (lineChord b d)).finrank_le
  rw [finrank_self] at u
  have k := k4 (lineFour a b c d) le_sup_left four
  omega

lemma line_two_equations {x y u v : ℚ} (nz : ¬ (x = 0 ∧ y = 0))
    (p : x*u + y*v = 0) (q : x*v - y*u = 0) : u = 0 ∧ v = 0 := by
  have t : x^2 + y^2 ≠ 0 := by
    simpa [add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)] using nz
  constructor
  · exact (mul_eq_zero.mp (show (x^2 + y^2)*u = 0 by linear_combination x*p - y*q)).resolve_left t
  exact (mul_eq_zero.mp (show (x^2 + y^2)*v = 0 by linear_combination y*p + x*q)).resolve_left t

include km sym size k5 left right ab bc cd de ef fa in
lemma line_six_span (five : finrank ℚ (lineFive a b c d e) = 5) :
    finrank ℚ (lineSix a b c d e f) = 6 := by
  apply branch_expand five
  intro m
  obtain ⟨p,q,r,t,u,eq⟩ := lineFive_coords m
  have rt : ¬ (r = 0 ∧ t = 0) := by
    rintro ⟨z,w⟩
    apply left
    rw [← eq,z,w,zero_smul,zero_smul,add_zero,add_zero]
    exact Submodule.mem_sup.mpr ⟨_,lineSide_add a b p q,_,Submodule.mem_span_singleton.mpr ⟨u,rfl⟩,rfl⟩
  have qr : ¬ (q = 0 ∧ r = 0) := by
    rintro ⟨z,w⟩
    apply right
    rw [← eq,z,w,zero_smul,zero_smul,add_zero,add_zero,add_assoc,add_comm]
    exact Submodule.mem_sup.mpr ⟨_,lineSide_add d e t u,_,Submodule.mem_span_singleton.mpr ⟨p,rfl⟩,rfl⟩
  let R := (lineChord a e).prod ((lineChord b d).prod
    ((r • lineChord a d - t • lineChord a c).prod (q • lineChord c e - r • lineChord b e)))
  have det : ∀ B ∈ Q, R B = 0 → ∀ x ∈ lineFive a b c d e, B x x = 0 := by
    intro B h z x mx
    change (B a e,B b d,r*B a d - t*B a c,q*B c e - r*B b e) = ((0:ℚ),0,0,0) at z
    simp only [Prod.mk.injEq] at z
    obtain ⟨ae,bd,h1,h2⟩ := z
    obtain ⟨aa,yab,_⟩ := lineSide_values (sym B h) (ab B h)
    obtain ⟨_,yde,ee⟩ := lineSide_values (sym B h) (de B h)
    have af := branch_polar (sym B h) (fa B h) lineSide_right lineSide_left
    have fe := branch_polar (sym B h) (ef B h) lineSide_right lineSide_left
    rw [← eq] at af fe
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      aa,yab,ae,yde,ee,mul_zero,add_zero,zero_add] at af fe
    obtain ⟨ac,ad⟩ := line_two_equations rt af h1
    obtain ⟨be,ce⟩ := line_two_equations qr fe h2
    obtain ⟨i,j,k,l,g,rfl⟩ := lineFive_coords mx
    rw [line_eval_five (sym B h) (ab B h) (bc B h) (cd B h) (de B h)]
    simp [ac,ad,bd,be,ce,ae]
  have v := line_read_bound km sym size R det
  have y := (Q.map R).finrank_le
  simp only [finrank_prod,finrank_self] at y
  have k := k5 (lineFive a b c d e) (le_trans le_sup_left le_sup_left) five
  omega

lemma line_square_split {x y : ℚ} (h : x + y*y = 0) (n : 0 ≤ x) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg n (mul_self_nonneg y)).mp h
  exact ⟨a,mul_self_eq_zero.mp b⟩

include km sym size k4 k5 four out far ab bc cd de ea in
theorem line_pentagon :
    finrank ℚ (lineFive a b c d e) = 5 ∧ finrank ℚ (K (lineFive a b c d e)) = 4 ∧
    ∀ x ∈ lineFive a b c d e, (∀ B ∈ Q, B x x = 0) →
      x ∈ lineSide a b ∨ x ∈ lineSide b c ∨ x ∈ lineSide c d ∨ x ∈ lineSide d e ∨
      x ∈ lineSide e a := by
  have five := line_five_span km sym size k4 four out far ab bc cd de
  have ae (B) (h : B ∈ Q) := branch_polar (sym B h) (ea B h) lineSide_right lineSide_left
  have det : ∀ B ∈ Q, lineReadFive a b c d e B = 0 → ∀ x ∈ lineFive a b c d e, B x x = 0 := by
    intro B h z x m
    obtain ⟨p,q,r,t,u,rfl⟩ := lineFive_coords m
    change ((B a c,B a d,B b d),B b e,B c e) = (((0:ℚ),0,0),0,0) at z
    simp only [Prod.mk.injEq] at z
    rw [line_eval_five (sym B h) (ab B h) (bc B h) (cd B h) (de B h)]
    simp [z,ae B h]
  have k := k5 (lineFive a b c d e) (le_trans le_sup_left le_sup_left) five
  have dim : finrank ℚ ChordsFive = 5 := by simp [ChordsFive,ChordsFour,finrank_prod]
  obtain ⟨rank,full⟩ := line_read_full km sym size _ det (by rw [dim]; omega)
  refine ⟨five,by omega,?_⟩
  intro x m null
  obtain ⟨p,q,r,t,u,rfl⟩ := lineFive_coords m
  obtain ⟨B,h,z⟩ := full ((p*r,p*t,q*t),q*u,r*u)
  change ((B a c,B a d,B b d),B b e,B c e) = ((p*r,p*t,q*t),q*u,r*u) at z
  simp only [Prod.mk.injEq] at z
  have y := null B h
  rw [line_eval_five (sym B h) (ab B h) (bc B h) (cd B h) (de B h)] at y
  simp only [z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2,ae B h,mul_zero,add_zero] at y
  have y1 := (mul_eq_zero.mp y).resolve_left (by norm_num)
  obtain ⟨y2,ru⟩ := line_square_split y1 (by simp only [← sq]; positivity)
  obtain ⟨y3,qu⟩ := line_square_split y2 (by simp only [← sq]; positivity)
  obtain ⟨y4,qt⟩ := line_square_split y3 (by simp only [← sq]; positivity)
  obtain ⟨y5,pt⟩ := line_square_split y4 (by simp only [← sq]; positivity)
  have pr := mul_self_eq_zero.mp y5
  by_cases n : p = 0
  · rw [n,zero_smul,zero_add]
    rcases line_path_four (a := b) (b := c) (c := d) (d := e) qt qu ru with m|m|m
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl m))
    exact .inr (.inr (.inr (.inl m)))
  rw [(mul_eq_zero.mp pr).resolve_left n,(mul_eq_zero.mp pt).resolve_left n,
    zero_smul,zero_smul,add_zero,add_zero,add_comm _ (u • e)]
  rcases line_path_three (a := e) (b := a) (c := b) ((mul_comm u q).trans qu) (q := p) with m|m
  · rw [add_assoc] at m
    exact .inr (.inr (.inr (.inr m)))
  rw [add_assoc] at m
  exact .inl m

include km sym size k4 k5 k6 four out far left right ab bc cd de ef fa in
theorem line_hexagon :
    finrank ℚ (lineSix a b c d e f) = 6 ∧ finrank ℚ (K (lineSix a b c d e f)) = 0 ∧
    ∀ x ∈ lineSix a b c d e f, (∀ B ∈ Q, B x x = 0) →
      x ∈ lineSide a b ∨ x ∈ lineSide b c ∨ x ∈ lineSide c d ∨ x ∈ lineSide d e ∨
      x ∈ lineSide e f ∨ x ∈ lineSide f a := by
  have five := line_five_span km sym size k4 four out far ab bc cd de
  have six := line_six_span km sym size k5 left right ab bc cd de ef fa five
  have det : ∀ B ∈ Q, lineReadSix a b c d e f B = 0 → ∀ x ∈ lineSix a b c d e f, B x x = 0 := by
    intro B h z x m
    obtain ⟨p,q,r,t,u,v,rfl⟩ := lineSix_coords m
    change ((((B a c,B a d,B b d),B b e,B c e),B a e),B b f,B c f,B d f) =
      (((((0:ℚ),0,0),0,0),0),0,0,0) at z
    simp only [Prod.mk.injEq] at z
    rw [line_eval_six (sym B h) (ab B h) (bc B h) (cd B h) (de B h) (ef B h) (fa B h)]
    simp [z]
  have k := k6 (lineSix a b c d e f) (le_trans (le_trans le_sup_left le_sup_left) le_sup_left) six
  have dim : finrank ℚ ChordsSix = 9 := by
    simp [ChordsSix,ChordsPath,ChordsFive,ChordsFour,finrank_prod]
  obtain ⟨_,full⟩ := line_read_full km sym size _ det (by rw [dim,k])
  refine ⟨six,k,?_⟩
  intro x m null
  obtain ⟨p,q,r,t,u,v,rfl⟩ := lineSix_coords m
  obtain ⟨B,h,z⟩ := full ((((p*r,p*t,q*t),q*u,r*u),p*u),q*v,r*v,t*v)
  change ((((B a c,B a d,B b d),B b e,B c e),B a e),B b f,B c f,B d f) =
    ((((p*r,p*t,q*t),q*u,r*u),p*u),q*v,r*v,t*v) at z
  simp only [Prod.mk.injEq] at z
  have y := null B h
  rw [line_eval_six (sym B h) (ab B h) (bc B h) (cd B h) (de B h) (ef B h) (fa B h)] at y
  simp only [z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.2.2,z.1.1.2.1,z.1.1.2.2,z.1.2,
    z.2.1,z.2.2.1,z.2.2.2] at y
  have y1 := (mul_eq_zero.mp y).resolve_left (by norm_num)
  obtain ⟨y2,tv⟩ := line_square_split y1 (by simp only [← sq]; positivity)
  obtain ⟨y3,rv⟩ := line_square_split y2 (by simp only [← sq]; positivity)
  obtain ⟨y4,qv⟩ := line_square_split y3 (by simp only [← sq]; positivity)
  obtain ⟨y5,pu⟩ := line_square_split y4 (by simp only [← sq]; positivity)
  obtain ⟨y6,ru⟩ := line_square_split y5 (by simp only [← sq]; positivity)
  obtain ⟨y7,qu⟩ := line_square_split y6 (by simp only [← sq]; positivity)
  obtain ⟨y8,qt⟩ := line_square_split y7 (by simp only [← sq]; positivity)
  obtain ⟨y9,pt⟩ := line_square_split y8 (by simp only [← sq]; positivity)
  have pr := mul_self_eq_zero.mp y9
  by_cases n : p = 0
  · rw [n,zero_smul,zero_add]
    rcases line_path_five (a := b) (b := c) (c := d) (d := e) (e := f)
      qt qu qv ru rv tv with m|m|m|m
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl m))
    · exact .inr (.inr (.inr (.inl m)))
    exact .inr (.inr (.inr (.inr (.inl m))))
  rw [(mul_eq_zero.mp pr).resolve_left n,(mul_eq_zero.mp pt).resolve_left n,
    (mul_eq_zero.mp pu).resolve_left n,zero_smul,zero_smul,zero_smul,
    add_zero,add_zero,add_zero,add_comm _ (v • f)]
  rcases line_path_three (a := f) (b := a) (c := b) ((mul_comm v q).trans qv) (q := p) with m|m
  · rw [add_assoc] at m
    exact .inr (.inr (.inr (.inr (.inr m))))
  rw [add_assoc] at m
  exact .inl m

end Conway99.Correspondence
