import Rule30.ForwardChainSweep

/-!
Changing a command's four data bits. The gap is untouched. In the
initial tape the change is confined to a finite interval. At the
record's read phase it is confined to the four literal cells exactly.
Every earlier record is protected at every physical tick.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

def load (x : Tape) (i : Nat) (d : Cell) : Tape := fun j =>
  if j=i then d.yes.a else if j=i+6 then d.yes.b else
  if j=i+30 then d.no.a else if j=i+33 then d.no.b else x j

def change (p : Program) (i : Nat) (d : Cell) : Program := fun j =>
  if j=i then ⟨d,(p i).gap⟩ else p j

variable (p : Program) (s : Bool) (i : Nat) (d : Cell)

theorem head_span (n : Nat) : base p (n+1)=(p 0).width+base (tail p) n := by
  induction n with
  | zero => rw [base,base,base,Nat.add_comm]
  | succ n ih =>
    rw [base,ih,Nat.add_assoc]
    conv => rhs;rw [base]
    rfl

theorem same_stock (q : Program) (a : ∀ j<i,p j=q j) (k : Nat) (b : 6+k<base p i) :
    stream p k=stream q k := by
  induction i generalizing p q k with
  | zero => rw [base] at b;omega
  | succ i ih =>
    rw [head_span] at b
    have u := a 0 (by omega)
    rw [expansion p,expansion q,← u]
    refine stable _ (n:=base (tail p) i-6) ?_ (by omega)
    intro j t
    exact ih (tail p) (tail q) (fun m h => a _ (by omega)) _ (by omega)

theorem size_same (k : Nat) : base (change p i d) k=base p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [base,ih,base,change]
    split
    · subst k;rfl
    rfl

theorem date_same (n r : Nat) : stamp (change p i d) n r=stamp p n r := by
  rw [stamp,width,size_same]
  rfl

theorem future_stock : shift (change p i d) (i+1)=shift p (i+1) := by
  funext j
  rw [shift,shift,change,if_neg (by omega)]

theorem before (k : Nat) (b : k<base p i) :
    seed (change p i d) s k=seed p s k := by
  rw [seed,seed,put,put]
  split
  · rfl
  exact (same_stock p i _ (fun j h => (if_neg (by omega : ¬j=i)).symm) _ (by omega)).symm

theorem shielded (t k : Nat) (b : k<base p i) :
    atTime (seed (change p i d) s) t k=atTime (seed p s) t k := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun j _ _ => before _ _ _ _ j (by omega))

theorem stage_tail : Loop.drop (stage p s i) (base p i)=
    attach (p i) (Loop.back .cold (stream (shift p (i+1)))) := by
  rw [(active p s i).supplies,suffix]

theorem untouched {j : Nat} (a : j≠0) (b : j≠6) (c : j≠30) (e : j≠33)
    (u v : Cell) (g : Nat) : code u g j=code v g j := by
  unfold code head put
  split
  · split
    · unfold data
      split <;> first | omega | rfl
    rfl
  rfl

theorem installed :
    stage (change p i d) s i=load (stage p s i) (base p i) d := by
  let q := change p i d
  have v : q i=⟨d,(p i).gap⟩ := if_pos rfl
  have a := (inspect q s i).cells
  rw [show base q i=base p i from size_same _ _ _ _,v,read] at a
  have b := congrArg (fun z => z.yes.a) a
  have c := congrArg (fun z => z.yes.b) a
  have e := congrArg (fun z => z.no.a) a
  have f := congrArg (fun z => z.no.b) a
  change stage q s i=_
  funext k
  rw [load]
  split
  · subst k;exact b
  split
  · subst k;exact c
  split
  · subst k;exact e
  split
  · subst k;exact f
  by_cases h : k<base p i
  · exact Loop.prefix_equal (before p s i d) _ _ h
  let j := k-base p i
  have x := congrFun (stage_tail q s i) j
  have y := congrFun (stage_tail p s i) j
  have t : base p i+j=k := by unfold j;omega
  rw [Loop.drop,show base q i=base p i from size_same _ _ _ _,t,v,
    show shift q (i+1)=shift p (i+1) from future_stock _ _ _] at x
  rw [Loop.drop,t] at y
  rw [x,y,attach,attach,put,put]
  simp only [Command.width]
  split
  · apply untouched <;> omega
  rfl

theorem support (k : Nat) (a : k<base p i ∨ base p i+33+2*i<k) :
    seed (change p i d) s k=seed p s k := by
  have x : steps (stage (change p i d) s i) i=seed (change p i d) s := cancel _ _
  have y : steps (stage p s i) i=seed p s := cancel _ _
  rw [← x,← y,installed]
  exact local_steps _ _ (fun j _ _ => by
    rw [load,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)])

end Rule30.Twin.Dual.Chain
