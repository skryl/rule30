import Rule30.ForwardLoomBobbinDrive

/-! A finite symbolic compiler test for another cyclic tag program
to run on the Bobbin residue FIFO. Each high at a given source phase
can represent a whole word of Bobbin residues. The test allows a
relation between the source tail phase and the Bobbin write phase. -/
namespace Rule30.DoubleRelay.Bobbin.Code
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word)
open CTS (Program Config)
set_option Elab.async false

abbrev Position (p : Program) := Fin p.size
abbrev Key (p : Program) := Position p → Tape
abbrev Alignment (p : Program) := Position p → Digit → Prop

variable {p : Program}

def shift (i : Position p) (n : Nat) : Position p :=
  ⟨(i.val+n)%p.size,Nat.mod_lt _ p.positive⟩

def encode (key : Key p) (i : Position p) : Word → Tape
  | [] => []
  | b::xs => (if b then key i else []) ++ encode key (shift i 1) xs

def emit (i : Position p) : Word → Word
  | [] => []
  | b::xs => (if b then p.rules i else []) ++ emit (shift i 1) xs

def rear (c : Config p) : Position p := shift c.phase c.tape.length

/-- The two obligations are finite. Each high has a nonempty code.
The output of the entire code at every allowed tail matches the
source appendant and leaves another allowed pair of write positions. -/
structure Valid (key : Key p) (align : Alignment p) : Prop where
  positive : ∀i,key i≠[]
  rule : ∀i j q,align j q →
    (send q (key i)).ones=encode key j (p.rules i) ∧
    align (shift j (p.rules i).length) (send q (key i)).write

def Holds (key : Key p) (align : Alignment p) (c : Config p) (s : State) :=
  s.ones=encode key c.phase c.tape ∧ align (rear c) s.write

def advance (s : State) : Nat → State
  | 0 => s
  | n+1 => advance (pop s) n

def amount (key : Key p) (c : Config p) :=
  if c.tape.head?=some true then (key c.phase).length else 0

def pass (c : Config p) : Config p := ⟨rear c,emit c.phase c.tape⟩

theorem zero (i : Position p) : shift i 0=i := by
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem add (i : Position p) (m n : Nat) : shift (shift i m) n=shift i (m+n) := by
  apply Fin.ext
  simp only [shift,Nat.mod_add_mod,Nat.add_assoc]

theorem wrap (i : Position p) (b : Bool) (w : Word) :
    shift i (b::w).length=shift (shift i 1) w.length := by
  rw [add,List.length_cons,Nat.add_comm]

theorem append (key : Key p) (i : Position p) (x y : Word) :
    encode key i (x++y)=encode key i x++encode key (shift i x.length) y := by
  induction x generalizing i with
  | nil => rw [List.length_nil,zero,encode,List.nil_append,List.nil_append]
  | cons b x ih => rw [List.cons_append,encode,encode,ih,wrap,List.append_assoc]

theorem process (q : Digit) (xs ys : Tape) :
    advance ⟨q,xs++ys⟩ xs.length=⟨(send q xs).write,ys++(send q xs).ones⟩ := by
  induction xs generalizing q ys with
  | nil => simp [advance,send.nil]
  | cons r xs ih =>
    simp only [List.cons_append,List.length_cons,advance,pop,List.append_assoc,ih,send.cons,pre]

variable {key : Key p} {align : Alignment p} {c : Config p} {s : State}

/-- Each source high consumes the length of its current code. Zero
steps are silent on the residue FIFO. The actual pending tail remains
ahead of the output, even when a rule changes the code lengths. -/
theorem step (v : Valid key align) (g : Holds key align c s) :
    Holds key align (CTS.next c) (advance s (amount key c)) := by
  rcases c with ⟨i,w⟩
  rcases s with ⟨q,r⟩
  cases w with
  | nil => exact g
  | cons b xs =>
    change r=encode key i (b::xs) ∧ align (shift i (b::xs).length) q at g
    rw [encode,wrap] at g
    obtain ⟨rfl,h⟩ := g
    cases b
    · exact ⟨rfl,h⟩
    have z := v.rule i (shift (shift i 1) xs.length) q h
    change Holds key align ⟨shift i 1,xs++p.rules i⟩
      (advance ⟨q,key i++encode key (shift i 1) xs⟩ (key i).length)
    rw [process,Holds,rear]
    simp only [append,List.length_append,←add,z.1,z.2,and_self]

/-- Prefix law for a generation. The caller may have supplied any
allowed pair of write phases before the prefix. -/
theorem sweep (v : Valid key align) (i j : Position p) (q : Digit) (w : Word)
    (h : align j q) :
    (send q (encode key i w)).ones=encode key j (emit i w) ∧
    align (shift j (emit i w).length) (send q (encode key i w)).write := by
  induction w generalizing i j q with
  | nil => simp [encode,emit,send.nil,zero,h]
  | cons b w ih =>
    cases b
    · exact ih (shift i 1) j q h
    obtain ⟨l,r⟩ := v.rule i j q h
    obtain ⟨a,e⟩ := ih (shift i 1) _ _ r
    simp only [encode,emit,if_true,send.append,pre,l,a,append,List.length_append,←add,e,and_self]

theorem generation (v : Valid key align) (g : Holds key align c s) :
    Holds key align (pass c) (turn s) := by
  have h := sweep v c.phase (rear c) s.write c.tape g.2
  rw [Holds,turn,g.1]
  exact h

end Rule30.DoubleRelay.Bobbin.Code
