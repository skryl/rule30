import Rule30.TwinRelayPatch

/-!
In the pair format four raw sites are independently writable. These
are the command, operand A, operand B and the last inversion. Selecting
B=1 and no final inversion gives a NAND between the command value and A.
-/
namespace Rule30.Twin.Loop
open RingScan

def install (x : Tape) (i : Nat) (u : Bool) (p : Op) : Tape := fun j =>
  if j=i then !u else if j=i+4 then p.a else if j=i+11 then p.b
  else if j=i+34 then p.neg else x j

variable {x y z : Tape} {i : Nat} {u : Bool} {p : Op}

theorem kept (q : Op) (v : Bool) (j : Nat)
    (a : j≠i) (b : j≠i+4) (c : j≠i+11) (d : j≠i+34) :
    install x i v q j=x j := by rw [install,if_neg a,if_neg b,if_neg c,if_neg d]

theorem previous (a : ∀ j<i,x j=y j) : track x i=track y i := by
  have d (r : Nat) : state (passes x r) i=state (passes y r) i :=
    before (fun _ h => prefix_equal a r _ h)
  have u : state x i=state y i := d 0
  have v : state (scan x) i=state (scan y) i := d 1
  have w : state (scan (scan x)) i=state (scan (scan y)) i := d 2
  rw [track,track,u,v,w]

theorem other (p q : Op) (j : Nat) (h : j≠0) (a : j≠7) (b : j≠30) :
    code p j=code q j := by
  unfold code
  split <;> first | contradiction | rfl

theorem Entry.install (e : Entry x i u (attach (.pair p) y)) (v : Bool) (q : Op) :
    Entry (Loop.install x i v q) i v (attach (.pair q) y) := by
  constructor
  · rw [← e.control]
    exact previous (fun j a => kept _ _ _ (by omega) (by omega) (by omega) (by omega))
  · intro r h
    cases r with
    | zero => exact if_pos rfl
    | succ r =>
      rw [kept _ _ _ (by omega) (by omega) (by omega) (by omega),e.signal _ h]
      cases r <;> rfl
  funext j
  rw [drop,Loop.install,if_neg (by omega),e.read]
  by_cases a : j=0
  · subst j;rw [if_pos (by omega)];rfl
  rw [if_neg (by omega)]
  by_cases b : j=7
  · subst j;rw [if_pos (by omega)];rfl
  rw [if_neg (by omega)]
  by_cases c : j=30
  · subst j;rw [if_pos (by omega)];rfl
  rw [if_neg (by omega)]
  simp only [attach,Instruction.bits,other p q j a b c]

def rerun (s : Script) (v : Bool) (k : Nat) (b : Bool) (q : Op) :=
  atTime (install (view s v k) (address k) b q) (tick (k+1)-tick k)

theorem settings (s : Script) (v : Bool) (k : Nat) (b : Bool) (q : Op)
    (h : s k=Instruction.pair p) :
    let w := rerun s v k b q
    w (address k+11)=(b ^^ q.diff) ∧
    w (address k+45)=advance q b ∧
    w (address (k+1))=(!advance q b) := by
  have e := running s v k
  rw [h] at e
  have a := e.install b q
  have f (j : Nat) (l : j<span (3*k)) :
      rerun s v k b q j=passes (install (stage s v k) (address k) b q) 3 j := by
    rw [rerun,restart _ _ _ l]
    refine prefix_equal ?_ 3 _ l
    intro r hr
    rw [install,install,seen _ _ _ _ hr]
  have z := room k
  dsimp only
  rw [step_at,f _ (by omega),f _ (by omega),f _ (by omega)]
  exact ⟨a.after.2.2,a.after.2.1,a.transfer.bit⟩

def nand (a b : Bool) := !(a && b)
def nandScript (x : Tape) : Script := fun k => .pair ⟨x k,true,false⟩

theorem nand_action (u a : Bool) : advance ⟨a,true,false⟩ u=nand u a := by
  cases u <;> cases a <;> rfl

theorem nand_feedback (x : Tape) (v : Bool) (k : Nat) (b a : Bool) :
    let w := rerun (nandScript x) v k b ⟨a,true,false⟩
    w (address k+45)=nand b a ∧ w (address (k+1))=(!nand b a) := by
  rw [← nand_action]
  exact (settings (nandScript x) v k b _ (p:=⟨x k,true,false⟩) rfl).2

theorem nand_actual (x : Tape) (v : Bool) (k : Nat) :
    let y := view (nandScript x) v k
    let w := view (nandScript x) v (k+1)
    y (address k+4)=x k ∧
    w (address k+45)=nand (!y (address k)) (y (address k+4)) ∧
    w (address (k+1))=(!w (address k+45)) := by
  have f := written (nandScript x) v k
  have a : view (nandScript x) v k (address k+4)=x k :=
    raw_program _ _ _ 0 (by decide)
  refine ⟨a,?_,f.2.2⟩
  rw [a,f.1,command_bit,Bool.not_not,eval]
  exact nand_action _ _

end Rule30.Twin.Loop
