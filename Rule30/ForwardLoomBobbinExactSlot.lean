import Rule30.ForwardLoomBobbinExact

/-! Two inert lengths allow arbitrary slot contents to have one
common width. A slot takes one binary branch per five generations.
At its last branch it sets the next phase and disappears. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Exact
open HiddenTile.Ivy.Fifo (Word)
open Action (Gate rep)

def five : Tape := [0,0,0,0,0]
def more : Tape := [0,0,1,1,0,0,3,3,1,1,1,1,4,3,3,3,0,0,1,1,1,0,0,0]

theorem five.ok (b : Bool) : passes (phaseOf b) 4 five []=true := by
  cases b <;> decide +kernel

theorem more.ok (b : Bool) : passes (phaseOf b) 4 more []=true := by
  cases b <;> decide +kernel

theorem silentRep {b : Bool} {u : Tape} (h : passes (phaseOf b) 4 u []=true) (n : Nat) :
    passes (phaseOf b) 4 (rep u n) []=true := by
  induction n with
  | zero => exact passes.empty _ _
  | succ n ih => exact passes.join h ih

def quiet (n : Nat) :=
  let r := (4+n%5*4)%5
  rep more r++rep five ((n+96-24*r)/5)

theorem quiet.ok (b : Bool) (n : Nat) : passes (phaseOf b) 4 (quiet n) []=true :=
  passes.join (silentRep (more.ok b) _) (silentRep (five.ok b) _)

theorem quiet.length (n : Nat) : (quiet n).length=n+96 := by
  have len (u : Tape) (m : Nat) : (rep u m).length=u.length*m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Action.rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
  rw [quiet]
  rw [List.length_append,len,len,show five.length=5 from rfl,show more.length=24 from rfl]
  omega

def pad (n : Nat) (u : Tape) := quiet (n-u.length)++u

theorem pad.length {n : Nat} {u : Tape} (l : u.length≤n) :
    (pad n u).length=n+96 := by rw [pad,List.length_append,quiet.length];omega

theorem Emit.afterQuiet {b : Bool} {p : Digit} {u v : Tape} {s : State}
    (h : Emit b p u s) (e : passes (phaseOf b) 4 v []=true) : Emit b p (v++u) s := by
  obtain ⟨w,t,g⟩ := h
  exact ⟨w,passes.join e t,g⟩

theorem Emit.pad {b : Bool} {p : Digit} {u : Tape} {s : State}
    (h : Emit b p u s) (n : Nat) : Emit b p (Exact.pad n u) s :=
  h.afterQuiet (quiet.ok _ _)

theorem mux.bound (u v : Tape) : (mux u v).length≤65*(u.length+v.length) := by
  have len (r : Digit) : (west r).length≤65 ∧ (east r).length≤65 := by decide +revert
  have block (f : Digit → Tape) (a : ∀r,(f r).length≤65) (x : Tape) :
      (x.flatMap f).length≤65*x.length := by
    induction x with
    | nil => exact Nat.zero_le _
    | cons b x ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := a b
      omega
  rw [mux,List.length_append]
  have := block west (fun r=>(len r).1) u
  have := block east (fun r=>(len r).2) v
  omega

theorem branch.bound (p q : Digit) (s t : State) {n : Nat}
    (l : s.ones.length≤n) (g : t.ones.length≤n) :
    (branch p q s t).length≤130*(5*n+4) := by
  have h (a : Digit) (u : State) : (key a u).length≤5*u.ones.length+4 := by
    rw [key,middle,List.length_map]
    exact cost _ _ _
  have e := mux.bound (key p s) (key q t)
  have i := h p s
  have j := h q t
  unfold branch;omega

def cap : Nat → Nat
  | 0 => 130*4
  | n+1 => 130*(5*(cap n+96)+4)

def event (b : Bool) := State.mk (phaseOf b) []
def hold (u : Tape) := State.mk 0 u

def node : Nat → Gate → Tape
  | 0,g => pad (cap 0) (branch 0 0 (event (g [false])) (event (g [true])))
  | n+1,g => pad (cap (n+1)) (branch 0 0
      (hold (node n (fun v=>g (false::v)))) (hold (node n (fun v=>g (true::v)))))

theorem node.length (n : Nat) (g : Gate) : (node n g).length=cap n+96 := by
  induction n generalizing g with
  | zero =>
    rw [node]
    exact pad.length (branch.bound _ _ _ _ (n:=0) (Nat.le_refl _) (Nat.le_refl _))
  | succ n ih =>
    rw [node]
    apply pad.length
    exact branch.bound _ _ _ _ (n:=cap n+96) (Nat.le_of_eq (ih _)) (Nat.le_of_eq (ih _))

theorem node.fire (g : Gate) (b : Bool) :
    Emit b 0 (node 0 g) (event (g [b])) := by
  rw [node]
  cases b <;> exact (branch.ok _ _ _ _ _).pad _

theorem node.advance (n : Nat) (g : Gate) (b : Bool) :
    Emit b 0 (node (n+1) g) (hold (node n (fun v=>g (b::v)))) := by
  rw [node]
  cases b <;> exact (branch.ok _ _ _ _ _).pad _

end Rule30.ForwardLoom.Bobbin.Fifo.Exact
