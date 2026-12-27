module

public import SquareGap.Range.QuadraticTest


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
set_option maxRecDepth 8192

abbrev Tile := Vertex × Dir × Dir

variable {p q r s : Tile} {e : Edge}

def ground (v : Vertex) : Site4 4 4 := (v.1,v.2.1,v.2.2,0)

def horizontal (e : Edge) : Link4 4 4 := (ground e.1,e.2.castSucc)

def plane (d : Dir × Dir) : Fin 4 × Fin 4 := (d.1.castSucc,d.2.castSucc)

lemma lift_step (v : Vertex) (d : Dir) :
    ground (stepVertexRect v d) = stepSite4 (ground v) d.castSucc := by
  fin_cases d <;> rfl

lemma horizontal_links (he : e ∈ links p) :
    horizontal e ∈ plaqLinks4 (ground p.1) (plane p.2).1 (plane p.2).2 := by
  simp only [links,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl <;> simp [horizontal,plaqLinks4,plane,lift_step]

lemma common_link (hp : p ∈ faces) (hq : q ∈ faces) (hne : p ≠ q) :
    (links p ∩ links q).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra hij
  have g : Function.Injective ground := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp [ground]
  have n : horizontal i ≠ horizontal j := by
    intro h
    exact hij (Prod.ext (g (congrArg Prod.fst h)) (Fin.castSucc_inj.mp (congrArg Prod.snd h)))
  have a {t : Tile} (ht : t ∈ faces) : plane t.2 ∈ plaqPairs4 :=
    mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr ((face_mem _).mp ht)⟩
  have h := Results.YMPlaquetteGap.plaquette_unique (by decide : 3 ≤ 4) (by decide : 3 ≤ 4)
    (a hp) (a hq) n (horizontal_links (mem_inter.mp hi).1) (horizontal_links (mem_inter.mp hj).1)
    (horizontal_links (mem_inter.mp hi).2) (horizontal_links (mem_inter.mp hj).2)
  exact hne (Prod.ext (g (congrArg Prod.fst h)) (Prod.ext
    (Fin.castSucc_inj.mp (congrArg (fun x => x.2.1) h)) (Fin.castSucc_inj.mp (congrArg (fun x => x.2.2) h))))

lemma edge_outside (hp : p ∈ faces) (A : Finset Tile) (ha : A ⊆ faces)
    (h : p ∉ A) (hn : A.card ≤ 3) : ∃ e ∈ links p, ∀ q ∈ A, e ∉ links q := by
  by_contra! h'
  have k : links p ⊆ A.biUnion (fun q => links p ∩ links q) := fun i hi => by
    obtain ⟨q,hq,hei⟩ := h' i hi
    exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hi,hei⟩⟩
  have t := (card_le_card k).trans card_biUnion_le
  have g : ∑ q ∈ A, (links p ∩ links q).card ≤ ∑ _ ∈ A, (1:ℕ) :=
    sum_le_sum fun q hq => common_link hp (ha hq) (by rintro rfl; contradiction)
  rw [links_card hp] at t
  simp at g
  omega

lemma vertex_step_sum (d : Dir) (f : Vertex → ℝ) :
    ∑ y : Vertex, f (stepVertexRect y d) = ∑ y : Vertex, f y := by
  let v : Vertex := stepVertexRect 0 d
  have e : ∀ y : Vertex, stepVertexRect y d = y + v := by
    intro y
    fin_cases d <;> ext <;> simp [v,stepVertexRect,finSuccMod,Fin.val_add]
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addRight v) f

lemma incidence_sum (F : Edge → ℝ) :
    ∑ p ∈ faces, ∑ e ∈ links p, F e = 4 * ∑ e, F e := by
  have a (v : Vertex) (i j : Dir) (hi : i ≠ j) :
      ∑ e ∈ links (v,i,j), F e = F (v,i) + F (stepVertexRect v i,j) +
        F (stepVertexRect v j,i) + F (v,j) := by
    simp [links,hi,hi.symm,step_neq,(step_neq _ _).symm,add_assoc]
  have h (i j : Dir) (hi : i ≠ j) :
      ∑ v : Vertex, ∑ e ∈ links (v,i,j), F e = 2*(∑ v : Vertex, F (v,i)) + 2*(∑ v : Vertex, F (v,j)) := by
    simp_rw [fun v => a v i j hi,sum_add_distrib,vertex_step_sum _ (fun x => F (x,j)),
      vertex_step_sum _ (fun x => F (x,i))]
    ring
  rw [faces,sum_product,sum_comm,pairs_eq]
  simp only [sum_insert (by decide : ((0:Dir),(1:Dir)) ∉ ({(0,2),(1,2)} : Finset _)),
    sum_insert (by decide : ((0:Dir),(2:Dir)) ∉ ({(1,2)} : Finset _)),sum_singleton,
    h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)]
  rw [show ∑ e, F e = ∑ v : Vertex, ∑ i : Dir, F (v,i) from Fintype.sum_prod_type F]
  simp_rw [Fin.sum_univ_three,sum_add_distrib]
  ring

lemma count_incidence (i : Edge) : (∑ p ∈ faces, if i ∈ links p then (1:ℝ) else 0) = 4 := by
  have h := incidence_sum (fun j => if i = j then 1 else 0)
  simpa using h


lemma common_count (hp : p ∈ faces) :
    (∑ q ∈ faces.erase p, ((links p ∩ links q).card:ℝ)) = 12 := by
  have a (q : Tile) :
      ((links p ∩ links q).card:ℝ) = ∑ i ∈ links p, if i ∈ links q then (1:ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  have h : (∑ q ∈ faces, ((links p ∩ links q).card:ℝ)) = 16 := by
    simp_rw [a]
    rw [sum_comm]
    simp only [count_incidence,sum_const,links_card hp]
    norm_num
  rw [← add_sum_erase _ _ hp,inter_self,links_card hp] at h
  norm_num at h
  linarith

lemma pair_totals (hp : p ∈ faces) (w : Tile → ℝ) (a b c : ℝ)
    (ha : w p = a)
    (hb : ∀ q ∈ faces, p ≠ q → (links p ∩ links q).Nonempty → w q = b)
    (hc : ∀ q ∈ faces, p ≠ q → ¬(links p ∩ links q).Nonempty → w q = c) :
    (∑ q ∈ faces, w q) = a + 12*b + 179*c := by
  rw [← add_sum_erase _ _ hp,ha]
  have h (q : Tile) (hq : q ∈ faces.erase p) :
      w q = c + (b-c) * ((links p ∩ links q).card:ℝ) := by
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    by_cases h : (links p ∩ links q).Nonempty
    · have h1 := card_pos.mpr h
      have h2 := common_link hp hq hn.symm
      rw [hb q hq hn.symm h,show (links p ∩ links q).card = 1 by omega]
      norm_num
    rw [hc q hq hn.symm h,not_nonempty_iff_eq_empty.mp h]
    simp
  rw [sum_congr rfl h,sum_add_distrib,← Finset.mul_sum,common_count hp,sum_const,card_erase_of_mem hp,count_faces]
  norm_num
  ring

end Results.YMSquareBound.Range.Cubic
