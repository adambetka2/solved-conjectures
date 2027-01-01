module

public import Conway99.Coincidence

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q s t a b e f : V}

abbrev Walk (G : _root_.SimpleGraph V) := {q : V × V × V × V // circuit G q.1 q.2.1 q.2.2.1 q.2.2.2}

namespace Walk

def of (w : circuit G x u y v) : Walk G := ⟨(x,u,y,v),w⟩

def meets (w : Walk G) : Prop :=
  ∃ r g k, Coincidence G r w.1.2.1 w.1.2.2.1 g k w.1.1 w.1.2.2.2

lemma turn_exists (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : ∃ l : Walk G,
    l.1.1 = w.1.2.2.2 ∧ l.1.2.1 = w.1.2.2.1 ∧ G.Adj w.1.2.1 l.1.2.2.1 := by
  obtain ⟨⟨x,u,y,v⟩,w⟩ := w
  obtain ⟨r,ur,yr⟩ := Diagonal.triangle h w.2.2.2.1
  have vr : ¬ G.Adj v r := fun e => w.2.1
    (Diagonal.unique h yr w.2.2.2.1.symm ur.symm w.2.2.2.2.1 e.symm)
  have ne : v ≠ r := fun e => w.rot.missing h (e ▸ ur)
  obtain ⟨k,l⟩ := fourth h ne vr w.2.2.2.2.1.symm yr
  exact ⟨⟨(v,y,r,k),l⟩,rfl,rfl,ur⟩

noncomputable def turn (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : Walk G := (turn_exists h w).choose

lemma turn_of (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) : turn h (of w) = of l := by
  obtain ⟨a,b,c⟩ := (turn_exists h (of w)).choose_spec
  change (turn h (of w)).1.1 = v at a
  change (turn h (of w)).1.2.1 = y at b
  change G.Adj u (turn h (of w)).1.2.2.1 at c
  generalize turn h (of w) = z at a b c
  obtain ⟨⟨v',y',r',k'⟩,z⟩ := z
  change v' = v at a
  change y' = y at b
  change G.Adj u r' at c
  subst a b
  have e : r' = r := Diagonal.unique h w.2.2.2.1 c z.2.2.2.1 s l.2.2.2.1
  subst e
  have f : k' = k := fourth_unique h l z
  subst f
  rfl

lemma turn_form (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    ∃ r k, ∃ l : circuit G w.1.2.2.2 w.1.2.2.1 r k, G.Adj w.1.2.1 r ∧ turn h w = of l := by
  obtain ⟨⟨x,u,y,v⟩,w⟩ := w
  obtain ⟨a,b,c⟩ := (turn_exists h ⟨(x,u,y,v),w⟩).choose_spec
  generalize i : (turn_exists h ⟨(x,u,y,v),w⟩).choose = z at a b c
  obtain ⟨⟨v',y',r',k'⟩,z⟩ := z
  change v' = v at a
  change y' = y at b
  subst a b
  exact ⟨r',k',z,c,i⟩

lemma turn_injective (h : G.IsSRGWith 99 14 1 2) : Function.Injective (turn (G := G) h) := by
  intro w z m
  obtain ⟨r,k,l,a,b⟩ := turn_form h w
  obtain ⟨r',k',l',a',b'⟩ := turn_form h z
  rw [b,b'] at m
  obtain ⟨⟨x,u,y,v⟩,w⟩ := w
  obtain ⟨⟨x',u',y',v'⟩,z⟩ := z
  have q := congrArg Subtype.val m
  simp only [of,Prod.mk.injEq] at q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := q
  have e : u = u' := Diagonal.unique h l.2.2.2.1 w.2.2.2.1.symm a.symm z.2.2.2.1.symm a'.symm
  subst e
  have e : x = x' := (fourth_unique h w.rot z.rot).symm
  subst e
  rfl

noncomputable def step (h : G.IsSRGWith 99 14 1 2) : Equiv.Perm (Walk G) :=
  Equiv.ofBijective (turn h) (Finite.injective_iff_bijective.mp (turn_injective h))

lemma step_of (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (l : circuit G v y r k)
    (s : G.Adj u r) : step h (of w) = of l := turn_of h w l s

end Walk

open Walk

lemma walk_cases (w : Walk G) : ∃ x u y v, ∃ q : circuit G x u y v, w = of q := by
  obtain ⟨⟨x,u,y,v⟩,q⟩ := w
  exact ⟨x,u,y,v,q,rfl⟩

lemma meets_cases (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets) :
    ∃ r u y g k x v, ∃ c : Coincidence G r u y g k x v, w = of (c.walk h) := by
  obtain ⟨⟨x,u,y,v⟩,w⟩ := w
  obtain ⟨r,g,k,c⟩ := m
  exact ⟨r,u,y,g,k,x,v,c,rfl⟩

lemma meets_of (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    (of (c.walk h)).meets := ⟨r,g,k,c⟩

lemma meets_next (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.meets) : ¬ (step h w).meets := by
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  rw [step_of h (c.walk h) (c.side h) c.ru.symm]
  rintro ⟨t,a,b,l⟩
  change Coincidence G t y r a b v k at l
  have e : t = u := Diagonal.unique h c.ry.symm l.ru.symm l.ry.symm c.uy.symm c.ru
  exact c.consecutive h (e ▸ l)

lemma step_two (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    ∃ p, ∃ l : circuit G k r u p, step h (step h (of (c.walk h))) = of l := by
  obtain ⟨p,l⟩ := fourth h (c.ne h).1.symm (fun i => (c.far h).2.1 i.symm) c.rk.symm c.ru
  exact ⟨p,l,by rw [step_of h (c.walk h) (c.side h) c.ru.symm,step_of h (c.side h) l c.uy.symm]⟩

lemma step_three (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (d : Coincidence G r u y k g p q) :
    step h (step h (step h (of (c.walk h)))) = of (d.walk h) := by
  have l : circuit G k r u p :=
    ⟨(c.ne h).1.symm,(d.end_apart h).1.symm,c.rk.symm,c.ru,d.xu.symm,d.xg⟩
  rw [step_of h (c.walk h) (c.side h) c.ru.symm,step_of h (c.side h) l c.uy.symm,
    step_of h l (d.walk h) c.ry]

def Walk.double (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : Prop :=
  w.meets ∧ (step h (step h (step h w))).meets

lemma double_cases (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.double h) :
    ∃ r u y g k x v p q, ∃ c : Coincidence G r u y g k x v, Coincidence G r u y k g p q ∧
      w = of (c.walk h) := by
  obtain ⟨m,n⟩ := m
  obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
  obtain ⟨p,l,e⟩ := step_two h c
  rw [e] at n
  obtain ⟨y',q,l',a,b⟩ := turn_form h (of l)
  change circuit G p u y' q at l'
  change G.Adj r y' at a
  have o : y' = y := Diagonal.unique h c.ru a l'.2.2.2.1 c.ry c.uy
  subst o
  have st : step h (of l) = of l' := b
  rw [st] at n
  obtain ⟨t,a',b',d⟩ := n
  change Coincidence G t u y' a' b' p q at d
  have e1 : t = r := Diagonal.unique h c.uy d.ru.symm d.ry.symm c.ru.symm c.ry.symm
  subst e1
  have e2 : a' = k := Coincidence.pair h l.rot d.rg d.xg d.ug.symm
  subst e2
  have e3 : b' = g := Diagonal.unique h c.rk d.rk d.gk c.rg c.gk.symm
  subst e3
  exact ⟨t,u,y',b',a',x,v,p,q,c,d,rfl⟩

lemma double_period (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.double h) :
    step h (step h (step h (step h (step h (step h w))))) = w := by
  obtain ⟨r,u,y,g,k,x,v,p,q,c,d,rfl⟩ := double_cases h m
  rw [step_three h c d,step_three h d c]

lemma same_walk (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (d : Coincidence G t u y a b x v) : t = r ∧ a = g ∧ b = k := by
  have e1 : t = r := Diagonal.unique h c.uy d.ru.symm d.ry.symm c.ru.symm c.ry.symm
  subst e1
  have l : circuit G t u x g := ⟨(c.end_apart h).1.symm,c.ug,c.ru,c.xu.symm,c.xg,c.rg.symm⟩
  have e2 : a = g := Coincidence.pair h l d.rg d.xg d.ug.symm
  subst e2
  exact ⟨rfl,rfl,Diagonal.unique h c.rg d.rk d.gk c.rk c.gk⟩

open Classical in
noncomputable def swapWalk (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : Walk G :=
  if m : w.meets then
    of (m.choose_spec.choose_spec.choose_spec.swap.walk h) else w

lemma swap_of (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v) :
    swapWalk h (of (c.walk h)) = of (c.swap.walk h) := by
  have m := meets_of h c
  rw [swapWalk,dite_eq_left m]
  have d := m.choose_spec.choose_spec.choose_spec
  change Coincidence G m.choose u y m.choose_spec.choose m.choose_spec.choose_spec.choose x v at d
  obtain ⟨-,e2,e3⟩ := same_walk h c d
  exact Subtype.ext (Prod.ext rfl (Prod.ext e2 (Prod.ext e3 rfl)))

lemma swap_off (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : ¬ w.meets) : swapWalk h w = w :=
  dite_eq_right m

lemma swap_twice (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : swapWalk h (swapWalk h w) = w := by
  by_cases m : w.meets
  · obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
    rw [swap_of h c,swap_of h c.swap]
  · rw [swap_off h m,swap_off h m]

lemma swap_meets (h : G.IsSRGWith 99 14 1 2) (w : Walk G) : (swapWalk h w).meets ↔ w.meets := by
  by_cases m : w.meets
  · obtain ⟨r,u,y,g,k,x,v,c,rfl⟩ := meets_cases h m
    rw [swap_of h c]
    exact ⟨fun _ => m,fun _ => meets_of h c.swap⟩
  · rw [swap_off h m]

lemma double_swap (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (m : w.double h) :
    (swapWalk h w).double h := by
  obtain ⟨r,u,y,g,k,x,v,p,q,c,d,rfl⟩ := double_cases h m
  have e : Coincidence G r g k y u q p :=
    ⟨c.rg,c.rk,c.ry,c.ru,c.gk,c.uy.symm,d.vk,d.vy,d.xg,d.xu,d.xv.symm,(c.ne h).2.1.symm⟩
  rw [swap_of h c]
  refine ⟨meets_of h c.swap,?_⟩
  rw [step_three h c.swap e]
  exact meets_of h e

noncomputable def swapEquiv (h : G.IsSRGWith 99 14 1 2) : Equiv.Perm (Walk G) :=
  Function.Involutive.toPerm (swapWalk h) (swap_twice h)

noncomputable def chainMove (h : G.IsSRGWith 99 14 1 2) : Equiv.Perm (Walk G) :=
  ((step h).trans (step h)).trans (swapEquiv h)

lemma chain_apply (h : G.IsSRGWith 99 14 1 2) (w : Walk G) :
    chainMove h w = swapWalk h (step h (step h w)) := rfl

lemma chain_step (h : G.IsSRGWith 99 14 1 2) (c : Coincidence G r u y g k x v)
    (m : (chainMove h (of (c.walk h))).meets) :
    ∃ p q, ∃ d : Coincidence G y r u v q k p, chainMove h (of (c.walk h)) = of (d.swap.walk h) := by
  rw [chain_apply] at m ⊢
  obtain ⟨p,l,e⟩ := step_two h c
  rw [e] at m ⊢
  obtain ⟨a,b,q,d⟩ := (swap_meets h _).mp m
  change Coincidence G a r u b q k p at d
  have d' := c.link h d
  refine ⟨p,q,d',?_⟩
  exact swap_of h d'

theorem chain_four (h : G.IsSRGWith 99 14 1 2) {w : Walk G} (a : w.meets)
    (b : (chainMove h w).meets) (c : (chainMove h (chainMove h w)).meets)
    (d : (chainMove h (chainMove h (chainMove h w))).meets) : False := by
  obtain ⟨r,u,y,g,k,x,v,c0,rfl⟩ := meets_cases h a
  obtain ⟨p,q,c1,e1⟩ := chain_step h c0 b
  rw [e1] at c d
  obtain ⟨p',s,c2,e2⟩ := chain_step h c1.swap c
  rw [e2] at d
  obtain ⟨p'',t,c3,-⟩ := chain_step h c2.swap d
  exact c0.chain h c1 c2 c3

end Conway99.Correspondence
