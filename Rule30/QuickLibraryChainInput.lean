import Rule30.QuickLibraryChainGate

/-!
Two different comparisons. Substituting a phase of the intervening
band leaves the target intact until the two writes differ. Separately
the two data below the target are independently programmable with
one initial bit each. No intervention is used on the original orbit.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

def Above (x y : Row) (s : Int) := ∀ i>s, x i=y i

variable {x y : Row} {r s : Int} {p b : Nat} {l : Plan}

theorem Above.future (h : Above x y s) (t : Nat) :
    Above (moving x t) (moving y t) s := by
  intro i hi
  apply light_cone
  intro j lo _
  exact h j (by omega)

theorem Above.command (h : Above x y s) (t : Nat) :
    mask x s t=mask y s t ∧ near x s t=near y s t := by
  unfold mask near
  rw [h.future t (s+1) (by omega),h.future t (s+2) (by omega)]
  exact ⟨rfl,rfl⟩

private theorem tick (x : Row) (s : Int) (t : Nat) :
    moving x (t+1) s=(moving x t s ^^ mask x s t) := moving_step x t s

theorem Above.bit (h : Above x y s) (t : Nat) :
    moving x t s=(moving y t s ^^ (y s ^^ x s)) := by
  induction t with
  | zero =>
    rw [moving_zero,moving_zero]
    cases x s <;> cases y s <;> rfl
  | succ t ih =>
    have e := (h.command t).1
    rw [tick,tick,e,ih]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem Above.flip (h : Above y x s) (g : Flip x p s) : Flip y p s := by
  constructor
  · rw [h.bit]
    have u := g.1
    cases e : x s <;> cases f : y s <;> cases v : moving x p s <;> simp [e,f,v] at u ⊢
  intro i hi
  rw [h i hi,h.future p i hi,g.2 i hi]

theorem Link.copy (h : Link x p r s b l) (eq : Above y x s) : Link y p r s b l := by
  have u := h.target
  have high : Above y x r := fun i hi => eq i (by omega)
  refine ⟨high.flip h.prior,eq.flip h.next,h.fast,?_,?_,?_⟩
  · intro i hi
    rw [(eq.command _).1,(eq.command _).1,h.clear i hi]
  · intro m
    rw [(eq.command _).1,eq.future _ r u,h.drive]
  intro m
  rw [(eq.command _).2,(eq.command _).1,h.line]

def band (x : Row) (p b m : Nat) (s : Int) : Row := fun i =>
  if s<i then moving x (slot p b (m+1)) i else moving x (slot p b m) i

theorem Link.uniform (h : Link x p r s b l) (i : Nat) (lt : i<l.delay) (m : Nat) :
    mask x s (slot p b m+i)=mask x s (slot p b (m+1)+i) := by
  rw [←slot_add,←slot_add]
  induction m with
  | zero =>
    rw [slot_succ,show slot p (b+i) 0=b+i by simp [slot]]
    exact h.clear i lt
  | succ m ih => exact ih.symm.trans (repeated h.next _ m).1.symm

theorem Link.compare (h : Link x p r s b l) (m : Nat) :
    let z := moving x (slot p b m)
    let y := band x p b m s
    (∀ i, i≤s ∨ r<i → y i=z i) ∧ y r=(!z r) ∧
      (∀ u≤l.delay, moving y u s=moving z u s) ∧
      moving y (l.delay+1) s=(!moving z (l.delay+1) s) := by
  let u := slot p b m
  let v := slot p b (m+1)
  let y := band x p b m s
  have a : Above y (moving x v) s := by
    intro i hi
    simp [y,v,band,hi]
  have high := h.target
  have early (i : Nat) (le : i≤l.delay) : moving y i s=moving (moving x u) i s := by
    induction i with
    | zero =>
      rw [moving_zero,moving_zero]
      simp [y,band,u]
    | succ i ih =>
      have d : mask y s i=mask (moving x u) s i := by
        rw [(a.command i).1]
        simpa only [mask,near,moving_add] using (h.uniform i le m).symm
      rw [tick,tick,ih (by omega),d]
  refine ⟨?_,?_,early,?_⟩
  · intro i hi
    rw [band]
    split
    next a =>
      rw [slot_succ]
      exact ((h.prior.later _).2 i (by omega)).symm
    rfl
  · rw [band,if_pos high,source h.prior]
  have diff : mask y s l.delay=(!mask (moving x u) s l.delay) := by
    rw [(a.command _).1]
    have q := h.drive (m+1)
    rw [source h.prior,Plan.issue,Bool.not_xor] at q
    change mask x s (l.fire p b (m+1))=(!l.issue (moving x (slot p b m) r)) at q
    rw [←h.drive m] at q
    simpa only [Plan.fire,slot_add,mask,near,moving_add] using q
  change moving y (l.delay+1) s=(!moving (moving x u) (l.delay+1) s)
  rw [tick,tick,early _ (by omega),diff]
  simp

def put (x : Row) (s : Int) (v : Bool) : Row := fun i => if i=s then v else x i

private theorem set_bit (x : Row) (s : Int) (t : Nat) (v : Bool) :
    ∃ y, (∀ i, i≠s → y i=x i) ∧ moving y t s=v := by
  let y := put x s (x s ^^ (moving x t s ^^ v))
  have a (i : Int) (ne : i≠s) : y i=x i := by simp [y,put,ne]
  have u : Above y x s := fun i hi => a i (by omega)
  refine ⟨y,a,?_⟩
  rw [u.bit]
  simp [y,put]

theorem Link.inputs (h : Link x p r s b l) (m : Nat) (a u v w : Bool) :
    ∃ i<4, ∃ y, (∀ j, j≠s-1 → j≠s-2 → y j=x j) ∧ Link y p r s b l ∧
      moving y (slot p b (m+i)) r=a ∧
      moving y (l.fire p b (m+i)) s=u ∧
      moving y (l.fire p b (m+i)) (s-1)=v ∧
      moving y (l.fire p b (m+i)) (s-2)=w := by
  obtain ⟨i,lt,first,second⟩ := h.four m a u
  let t := l.fire p b (m+i)
  obtain ⟨z,jump,c⟩ := set_bit x (s-1) t v
  obtain ⟨y,skip,d⟩ := set_bit z (s-2) t w
  have high : Above y z (s-2) := fun i hi => skip i (by omega)
  have same (j : Int) (a : j≠s-1) (b : j≠s-2) := (skip j b).trans (jump j a)
  have eq : Above y x (s-1) := fun i hi => same i (by omega) (by omega)
  have u := h.target
  exact ⟨i,lt,y,same,h.copy (fun i hi => eq i (by omega)),
    (eq.future _ r (by omega)).trans first,(eq.future _ s (by omega)).trans second,
    (high.future _ (s-1) (by omega)).trans c,d⟩

end Rule30.Quick.Seven.Library.Chain
