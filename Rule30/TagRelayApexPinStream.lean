import Rule30.TagRelayApexPin
import Rule30.TagRelayApexStream

/-! A stream of eight-state updates. A comparison experiment can
replace just the generated bit at each visit. No edited bits enter
the western command sequence. With all visits untouched this is the
ordinary Rule 30 orbit from a single initial row. -/
namespace Rule30.TagRelay.Apex.Pin.Serial
open HiddenTile.Holly.Home.Sixteen (Ready placed)

abbrev Program := Nat → Mark → Bool → Mark
abbrev Edits := Nat → Option Bool

def quiet : Edits := fun _ => none
def task (p : Program) (n : Nat) : Table := fun m b => encode (p n m b)
def program (p : Program) : Stream.Program := fun n => command (task p n)
def tape (p : Program) := Stream.tape (program p)
def start (p : Program) (m : Mark) := Stream.input (program p) (encode m)

def state (p : Program) (m : Mark) (e : Edits) : Nat → Mark
  | 0 => m
  | n+1 =>
    let r := state p m e n
    p n r ((e n).getD (head r))

def read (x : Row) := run x 440031 42512
def applyAt (x : Row) (u : Option Bool) := write x (u.getD (read x))
def frame (x : Row) (e : Edits) : Nat → Row
  | 0 => x
  | n+1 => run (applyAt (frame x e n) (e n)) 101928

theorem untouched (x : Row) : applyAt x none=run x 440031 := by
  funext k
  rw [applyAt,Option.getD_none,write,replace,read]
  split
  · rename_i e
    rw [e]
  rfl

theorem one (x : Row) (u : Option Bool) (k : Int) :
    applyAt x u k≠run x 440031 k ↔ k=42512 ∧ u=some (!read x) := by
  cases u with
  | none => simp [untouched]
  | some b =>
    by_cases h : k=42512
    · subst k
      change replace (run x 440031) b 42512≠read x ↔ _
      rw [replace,if_pos rfl]
      cases b <;> cases e : read x <;> simp
    simp [applyAt,write,replace,h]

theorem raw (x : Row) (n : Nat) : frame x quiet n=run x (541959*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frame,ih,quiet,untouched,←run_add,←run_add]
    congr 1

variable {p : Program} {m : Mark} {x : Row}

theorem resume (g : Ready x (tape p 0) (encode m)) (e : Edits) (n : Nat) :
    Ready (frame x e n) (tape p n) (encode (state p m e n)) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have a : Ready (frame x e n) (drive (task p n) (tape p (n+1)))
        (encode (state p m e n)) :=
      ⟨ih.base.trans (Stream.installed (program p) n),ih.word⟩
    have t : read (frame x e n)=head (state p m e n) := sample a
    rw [frame,applyAt,t]
    exact result a _

theorem signal (g : Ready x (tape p 0) (encode m)) (e : Edits) (n : Nat) :
    read (frame x e n)=head (state p m e n) := by
  have r := resume g e n
  exact sample (m:=state p m e n) (f:=task p n) (y:=tape p (n+1))
    ⟨r.base.trans (Stream.installed (program p) n),r.word⟩

theorem generated (g : Ready x (tape p 0) (encode m)) (n : Nat) :
    run x (541959*n+440031) 42512=head (state p m quiet n) := by
  rw [run_add,←raw]
  exact signal g quiet n

theorem clock (p : Program) (i n : Nat) : Stream.size (program p) i n=541959*n := by
  induction n generalizing i with
  | zero => simp [Stream.size,Stream.take,Sequence.size]
  | succ n ih =>
    change 541959+Stream.size (program p) (i+1) n=_
    rw [ih]
    omega

theorem stencil (p : Program) (i n : Nat) (y : Row) (j : Int)
    (a : -(541959*(n:Int))≤j) (b : j<0) :
    tape p i j=Stream.prefixRow (program p) i n y j := by
  apply Stream.stencil _ _ _ _ _ b
  rw [clock]
  omega

theorem installed (p : Program) (m : Mark) :
    Ready (start p m) (tape p 0) (encode m) := placed _ _

/-- New high bit, two old bits preserved, low bit consumed. -/
def push (m : Mark) (b : Bool) : Mark := ⟨m.val/2+4*b.toNat,by cases b <;> simp <;> omega⟩
def fifo : Program := fun _ => push

theorem delay (m : Mark) (a b c : Bool) :
    head (push (push (push m a) b) c)=a := by decide +revert +kernel

/-- Any two intervening writes are allowed. The first write returns
to the very same site as an input, three visits later. -/
theorem feedback (g : Ready x (tape fifo 0) (encode m)) (e : Edits) (n : Nat) :
    read (frame x e (n+3))=(e n).getD (read (frame x e n)) := by
  rw [signal g,signal g,state,state,state]
  exact delay _ _ _ _

theorem committed (g : Ready x (tape fifo 0) (encode m)) (e : Edits) (n : Nat)
    (a : Bool) (u : e n=some a) : read (frame x e (n+3))=a := by
  rw [feedback g,u]
  rfl

theorem circulating (g : Ready x (tape fifo 0) (encode m)) (n : Nat) :
    run x (541959*(n+3)+440031) 42512=run x (541959*n+440031) 42512 := by
  have a := feedback g quiet n
  rw [raw,raw,quiet,Option.getD_none,read,read,←run_add,←run_add] at a
  exact a

def burst (a b c : Bool) : Edits
  | 0 => some a
  | 1 => some b
  | 2 => some c
  | _ => none

/-- Starting at the third return, use ordinary Rule 30 with no more
edits. One column then yields all three independently supplied bits. -/
theorem fifo_three (g : Ready x (tape fifo 0) (encode m)) (a b c : Bool) :
    let y := frame x (burst a b c) 3
    (run y 440031 42512,run y 981990 42512,run y 1523949 42512)=(a,b,c) := by
  let e := burst a b c
  let y := frame x e 3
  have p : read (frame x e 3)=a := committed g e 0 a rfl
  have q : read (frame x e 4)=b := committed g e 1 b rfl
  have r : read (frame x e 5)=c := committed g e 2 c rfl
  have s : frame x e 4=run y 541959 := by
    change run (applyAt y none) 101928=_
    rw [untouched,←run_add]
  have t : frame x e 5=run y 1083918 := by
    change run (applyAt (frame x e 4) none) 101928=_
    rw [s,untouched,←run_add,←run_add]
  rw [s,read,←run_add] at q
  rw [t,read,←run_add] at r
  change (run y 440031 42512,run y 981990 42512,run y 1523949 42512)=(a,b,c)
  change run y 440031 42512=a at p
  rw [show 541959+440031=981990 by decide] at q
  rw [show 1083918+440031=1523949 by decide] at r
  rw [p,q,r]

end Rule30.TagRelay.Apex.Pin.Serial
