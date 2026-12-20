import Rule30.TrackSpoolTape

/-! A single removed high in the X frame suppresses every Y pulse
at that or any later multiple of six in the old prefix. This is an
intervention theorem, separate from generation on the unedited run. -/
namespace Rule30.TrackSpool
open RingScan Carry
set_option Elab.async false

variable {p q n i j : Nat}

theorem slotPhase (hp : p%6=0) (r : Nat) : X (p+r)=decide (r%6<3) := by
  rw [X,Nat.add_mod,hp,Nat.zero_add,Nat.mod_mod]

theorem atStart (hp : p%6=0) : state X p=cold := by
  match p with
  | 0 => rfl
  | 1 => omega
  | p+2 =>
    rw [two_bits,round,Y,Y,if_neg (by simp;omega),if_neg (by simp;omega)]

private theorem firstBlock (hp : p%6=0) :
    state (replace X p false) (p+6)=hot := by
  have a : state (replace X p false) p=cold :=
    (before (fun _ h => if_neg (by omega))).trans (atStart hp)
  rw [state,state,state,state,state,state,a]
  simp only [replace,if_pos,if_neg (show p+1≠p by omega),if_neg (show p+2≠p by omega),
    if_neg (show p+3≠p by omega),if_neg (show p+4≠p by omega),if_neg (show p+5≠p by omega),
    slotPhase hp]
  rfl

theorem propagate (hp : p%6=0) (hn : 0<n) :
    state (replace X p false) (p+6*n)=hot := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : n=0
    · rw [a,Nat.zero_add,Nat.mul_one];exact firstBlock hp
    have z := ih (by omega)
    let u := p+6*n
    have e (r : Nat) : replace X p false (u+r)=decide (r%6<3) := by
      rw [replace,if_neg (by unfold u;omega)]
      exact slotPhase (by unfold u;omega) _
    rw [Nat.mul_succ,←Nat.add_assoc,state,state,state,state,state,state,z]
    rw [e 5,e 4,e 3,e 2,e 1,show replace X p false (p+6*n)=true from e 0]
    rfl

theorem suppress (hp : p%6=0) (hq : q%6=0) (le : p≤q) :
    scan (replace X p false) q=false := by
  rw [scan,state]
  by_cases h : q=p
  · subst q
    have a : state (replace X p false) p=cold :=
      (before (fun _ h => if_neg (by omega))).trans (atStart hp)
    rw [a,replace,if_pos rfl];rfl
  have s := propagate hp (show 0<(q-p)/6 by omega)
  rw [show p+6*((q-p)/6)=q by omega] at s
  rw [s,replace,if_neg h,X,decide_eq_true (by omega)]
  rfl

def cut (n p : Nat) := atTime (replace (view n false) p false) (yDate n-xDate n)

theorem afterCut (hn : 0<n) (l : q<start n) :
    cut n p q=scan (replace X p false) q := by
  have a := (wait (replace (view n false) p false) (start n) (start (n*2)) 7 q
    (by unfold start;omega) (by unfold start;omega) l).2
  refine a.trans (same_prefix ?_ q l)
  intro k hk
  rw [replace,replace,measured hn false hk]
  rfl

theorem high (hn : 0<n) (hp : p%6=0) (l : p<start n) (y : Bool) :
    view n y p=true := by
  rw [measured hn y l]
  cases y <;> simp [rays,X,Y,hp]

theorem drives (hp : p%6=0) (hq : q%6=0) (le : p≤q) (l : q<start n) :
    view n false p=true ∧ view n true q=true ∧ cut n p q=false := by
  have hn : 0<n := by unfold start at l;omega
  exact ⟨high hn hp (by omega) false,high hn hq l true,
    (afterCut hn l).trans (suppress hp hq le)⟩

theorem records (hi : i<n) (hj : j<n) (a : p∈offsets false) (b : q∈offsets true)
    (hp : p%6=0) (hq : q%6=0) :
    let u := whereAt n i false p
    let v := whereAt n j true q
    view n false u=true ∧ view n true v=true ∧ cut n u v=false := by
  have z : p<54 := (pattern false).2.1 _ a
  have px : whereAt n i false p=54*(n+i)+p := rfl
  have py : whereAt n j true q=108*(n+j)+q := rfl
  dsimp only
  exact drives (by rw [px];omega) (by rw [py];omega)
    (by rw [px,py];omega) (window hj b).2

theorem rebased (t p : Nat) (i : Int) :
    row (replace (atTime spike t) p false) i=
      if i+↑t=↑t-↑p then false else run (row spike) t (i+↑t) := by
  rw [←saved]
  by_cases e : 0<i
  · rw [blank _ _ e,blank _ _ e,if_neg (by omega)]
  rw [row,row,if_neg e,if_neg e,replace]
  split <;> split <;> first | rfl | omega

end Rule30.TrackSpool
