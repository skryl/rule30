import Rule30.BobbinLogicReturnCallsAgesDirectPrismJoint
import Rule30.BobbinLogicReturnCallsAgesQueue

/-! Treat every control as one word and erase all passive stores that
restore their entering phase history. The resulting autonomous test
has no guessed phase, duration, boundary between controls or output.
A successful finite replay certifies a pop at every input width. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Combined
open Drift (Sends)
open Action (act below)
open Tail.Pulse.Lock (row)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 12000

structure Model where
  phase : Digit
  head : Tape
  bulk : Tape
  control : Tape

def start (b : Bool) (c : Tape) : Model :=
  ⟨3,units (digit b),units 5,c⟩

def path (z : Model) (s v : Tape) :=
  ∃x,Sends s z.head x [] ∧ Sends x z.bulk x unitWord ∧
    z.phase::act z.control x=s++[3] ∧ below z.control x=v

def inlet (z : Model) := (send z.phase z.head).write

def next (z : Model) : Model :=
  ⟨(send (inlet z) z.control).write,row z.phase z.head,
    row (inlet z) z.bulk,row (inlet z) z.control⟩

def neutral (z : Model) := (send (inlet z) z.bulk).write=inlet z
def locked (z : Model) := z.phase=4 ∧ (3:Digit)∉z.head ∧ (3:Digit)∉z.control
def target (z : Model) := z.phase=3 ∧ z.head=[] ∧ z.bulk=unitWord

instance (z : Model) : Decidable (neutral z) := by unfold neutral; infer_instance
instance (z : Model) : Decidable (locked z) := by unfold locked; infer_instance
instance (z : Model) : Decidable (target z) := by unfold target; infer_instance

variable {z : Model} {s v c m t : Tape} {p : Digit} {b : Bool} {n : Nat}

theorem finish : path z [] v ↔ target z ∧ z.control=v := by
  constructor
  · rintro ⟨x,h,d,e,r⟩
    have g : []=x := h.1
    subst x
    exact ⟨⟨(List.cons.inj e).1,h.2,d.2⟩,r⟩
  rintro ⟨⟨w,h,d⟩,r⟩
  exact ⟨[],⟨rfl,h⟩,⟨rfl,d⟩,congrArg (fun a => [a]) w,r⟩

theorem advance : path z (p::s) v ↔ z.phase=p ∧ neutral z ∧ path (next z) s v := by
  constructor
  · rintro ⟨x,h,d,e,r⟩
    rw [List.cons_append] at e
    have a := (List.cons.inj e).1
    subst p
    have u := h.1
    rw [act] at u
    subst x
    have j := List.cons.inj d.1
    exact ⟨rfl,j.1,_,⟨rfl,h.2⟩,⟨j.2,d.2⟩,(List.cons.inj e).2,r⟩
  rintro ⟨a,g,x,h,d,e,r⟩
  subst p
  refine ⟨inlet z::x,⟨?_,h.2⟩,⟨?_,d.2⟩,?_,r⟩
  · exact congrArg (List.cons (inlet z)) h.1
  · exact (congrArg (fun a => a::act (next z).bulk x) g).trans
      (congrArg (List.cons (inlet z)) d.1)
  exact congrArg (List.cons z.phase) e

theorem openPath (h : path z s v) : ¬locked z := by
  induction s generalizing z with
  | nil =>
    intro f
    exact (show (3:Digit)≠4 by decide) ((finish.mp h).1.1.symm.trans f.1)
  | cons p s ih =>
    intro f
    apply ih (advance.mp h).2.2
    have j : inlet z=4 := (Ring.zero f.2.1 _).trans f.1
    rw [locked,next]
    simp only [j,f.1]
    exact ⟨Ring.zero f.2.2 _,(Tail.Pulse.Lock.follows _ f.2.1).1,
      (Tail.Pulse.Lock.follows _ f.2.2).1⟩

/-- The test stops early on a first target or a permanent obstruction.
A true result may mean that the replay budget was insufficient. -/
def test : Nat → Model → Bool
  | 0,_ => true
  | n+1,z => decide (target z) || (decide (neutral z) && !decide (locked z) && test n (next z))

theorem passes (h : path z s v) (n : Nat) : test n z=true := by
  induction n generalizing z s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rw [test,decide_eq_true (finish.mp h).1,Bool.true_or]
    | cons p s =>
      rw [test,decide_eq_true (advance.mp h).2.1,decide_eq_false (openPath h),
        ih (advance.mp h).2.2]
      simp

/-- Exact output at a specified duration. -/
def output : Nat → Model → Option Tape
  | 0,z => if target z then some z.control else none
  | n+1,z => if neutral z then output n (next z) else none

theorem exactReplay : output n z=some v ↔ ∃s,s.length=n ∧ path z s v := by
  induction n generalizing z with
  | zero =>
    simp only [output,List.length_eq_zero_iff,exists_eq_left,finish]
    split <;> simp_all
  | succ n ih =>
    rw [output]
    constructor
    · split
      · rename_i a
        intro h
        obtain ⟨s,d,r⟩ := ih.mp h
        exact ⟨z.phase::s,by rw [List.length_cons,d],advance.mpr ⟨rfl,a,r⟩⟩
      intro h;contradiction
    rintro ⟨s,d,r⟩
    cases s with
    | nil => simp at d
    | cons p s =>
      obtain ⟨_,a,k⟩ := advance.mp r
      rw [if_pos a]
      exact ih.mpr ⟨s,Nat.succ.inj d,k⟩

theorem pop (h : output n (start b c)=some v) (xs : Word) :
    turns (load c (b::xs)) n=load v xs := by
  obtain ⟨s,d,x,a,r,e,g⟩ := exactReplay.mp h
  have u : Sends s (data (b::xs)) x (data xs) := by
    rw [data,Tail.value,Nat.add_comm,units,Action.rep.add,Action.rep.mul]
    exact a.join (Scale.copies r (Tail.value xs))
  have j := u.join (show Sends x c (act c x) v from ⟨rfl,g⟩)
  have k := Scale.closes (i:=s) (p:=3) (q:=3) (a:=data (b::xs)++c)
    (by rw [j.1];exact e)
  rw [j.2,d] at k
  exact k

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Combined
