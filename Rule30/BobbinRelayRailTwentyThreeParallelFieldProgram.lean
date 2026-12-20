import Rule30.BobbinRelayRailTwentyThreeParallelFieldSelect

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two independent arithmetic inputs and a control field, followed
by optional physical zero or positive tests. A test writes its
Boolean answer to the carry for the next digit and clears the
counter. Only the instructions occur in the stock encoder.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

inductive Op
  | digit (a b : Bool) (mode : Mode)
  | compare (zero : Bool)
  deriving DecidableEq

structure Registers where
  data : Bool
  pulses : Nat
  deriving DecidableEq

def Op.change (r : Registers) : Op → Registers
  | .digit a b m => ⟨Parallel.carry r.data a b,update r.pulses m (sum r.data a b)⟩
  | .compare p => ⟨Select.test p (r.pulses==0),0⟩

def Op.permit (r : Registers) : Op → Prop
  | .digit a b m => Legal r.pulses m (sum r.data a b)
  | .compare _ => True

def Op.size : Op → Nat
  | .digit _ _ _ => 800
  | .compare _ => 72

def Op.ticks : Op → Nat
  | .digit _ _ _ => 540
  | .compare _ => 48

def Op.emit : Op → Tape → Tape
  | .digit a b m,s => beforeStep a b m s
  | .compare p,s => Select.load p s

abbrev Program := Nat → Op

variable {x y s : Tape} {n k i : Nat}

theorem Op.execute (o : Op) (r : Registers) (hn : 2≤n) (h : Running x n r.pulses r.data)
    (d : drop x n=o.emit s) (l : o.permit r) :
    Running (steps x o.ticks) (n+o.size) (o.change r).pulses (o.change r).data ∧
    drop (steps x o.ticks) (n+o.size)=s := by
  cases o with
  | digit a b m => exact afterStep (op:=m) hn h d l
  | compare p => exact Select.branch (pol:=p) hn h d

theorem localBack (u : Trace) (h : ∀j<k,x j=y j) :
    ∀j<k,Repeat.unscan u x j=Repeat.unscan u y j := by
  induction u generalizing x y with
  | nil => exact h
  | cons q u ih =>
    rw [Repeat.unscan,Repeat.unscan]
    apply ih
    intro j hj
    rw [send,send,sameCarry (x:=x) (y:=y) (l:=j+1) (fun r l => h r (by omega)) q]

theorem localJoin (w : Tape) (n : Nat) (h : ∀j<k,x j=y j) :
    ∀j<n+k,Rec.concat w n x j=Rec.concat w n y j := by
  intro j l
  rw [Rec.concat,Rec.concat]
  split
  · rfl
  exact h _ (by omega)

theorem localField (w : List Bool) (h : ∀j<k,x j=y j) :
    ∀j<width w+k,prefixTape w x j=prefixTape w y j := by
  induction w with
  | nil => simpa [width,prefixTape] using h
  | cons b w ih =>
    rw [width,Nat.add_assoc,prefixTape,prefixTape]
    exact localJoin _ _ ih

theorem Op.locality (o : Op) (h : ∀j<k,x j=y j) :
    ∀j<o.size+k,o.emit x j=o.emit y j := by
  cases o with
  | digit a b m =>
    have t := localField (command a b m) (localBack (stack 45) h)
    rw [(shape _ _ _).2] at t
    exact t
  | compare p =>
    have t := localJoin (Select.key p).testBit 16
      (localBack (Select.lead p) (localField Select.finish (localBack (stack 3) h)))
    rw [show width Select.finish=56 by rfl,←Nat.add_assoc] at t
    exact t

theorem Op.span (o : Op) : 1≤o.size := by cases o <;> simp [Op.size]

def write (f : Program) (j : Nat) : Nat → Tape
  | 0 => empty
  | r+1 => (f j).emit (write f (j+1) r)

def code (f : Program) (j : Nat) : Tape := fun i => write f j (i+1) i

theorem matchPrefix (f : Program) (j k m i : Nat) (l : i<k) (e : k≤m) :
    write f j k i=write f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have u := (f j).span
      exact (f j).locality (k:=k) (fun r hr => ih _ _ r hr (by omega)) _ (by omega)

theorem openCode (f : Program) (j : Nat) :
    code f j=(f j).emit (code f (j+1)) := by
  funext i
  change write f j (i+1) i=_
  have u := (f j).span
  exact (f j).locality (k:=i)
    (fun r hr => (matchPrefix f (j+1) (r+1) i r (by omega) hr).symm) i (by omega)

theorem same {f g : Program} {j k : Nat} (h : ∀ i,f (j+i)=g (k+i)) :
    code f j=code g k := by
  have e (m : Nat) : write f j m=write g k m := by
    induction m generalizing j k with
    | zero => rfl
    | succ m ih =>
      rw [write,write,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i
  exact congrFun (e (i+1)) i

end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
