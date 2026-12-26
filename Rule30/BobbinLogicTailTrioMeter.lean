import Rule30.BobbinLogicTailTrioFork

/-! The number of labels generated at phase four controls a
subsequent operation. Five additional writes have no effect on
the decision. The population in front remains available. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Meter
open Drift (Sends convert realizes)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

def meter (m : Nat) := rep [1] m ++ [2]
def heat (t : Nat) := rep [4,4,4] t
def address (b : Bool) (j : Nat) := 5*j + (if b then 0 else 1)

theorem writes (m t : Nat) :
    Sends (heat t) (meter m) (heat t) (meter (m+t)) := by
  have once (n : Nat) : Sends [4,4,4] (meter n) [4,4,4] (meter (n+1)) := by
    have a : Sends [4,4,4] [1] [4,4,4] [1] := ⟨rfl,rfl⟩
    have e : Sends [4,4,4] [2] [4,4,4] [1,2] := ⟨rfl,rfl⟩
    have z := Sends.join (Scale.copies a n) e
    rw [meter,meter,rep.add,List.append_assoc]
    exact z
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t h =>
    have e : heat (t+1)=heat t ++ [4,4,4] := Action.rep.back _ _
    rw [e,← Nat.add_assoc]
    exact h.thenRun (once _)

def inlet (b : Bool) : Tape := if b then [0,1,4,3,1,3,2] else [1,2,1,2,4,0,0]
def outlet (b : Bool) : Tape := if b then [0,0,1,4,3,2,3] else [1,1,2,2,2,4,0]
def inward (b : Bool) := [1,0] ++ (inlet b ++ [0])
def outward (b : Bool) := [1] ++ (outlet b ++ Echo.after b)
def before : Tape := [2,2,0,0,0,0,3,3,1,1,3,3,4,3]
def behind : Tape := [2,2,1,1,1,4,0,1,1,1,1,2,2,2,2,1,1,0,0,0,0,2,2,2,2]

theorem test (b : Bool) (j : Nat) :
    Sends (inward b) (meter (address b j)) (outward b) [] := by
  have a : Sends (inward b) (rep [1] 5) (inward b) [] := by
    apply Reel.sound
    decide +revert +kernel
  have u : Sends (inward b) (meter (address b 0)) (outward b) [] := by
    clear a
    apply Reel.sound
    decide +revert +kernel
  induction j with
  | zero => exact u
  | succ j h =>
    have e : address b (j+1)=5+address b j := by unfold address;omega
    rw [meter,e,rep.add,List.append_assoc]
    exact a.join h

theorem gate (b : Bool) :
    Sends (pulse (signal b)) before (inlet b) [] ∧
    Sends (outlet b) behind (pulse (signal b)) [] := by
  constructor <;> apply Reel.sound <;> decide +revert +kernel

def front := convert [0,0] [1,0] (rightLink ++ before)
def rear (f : Bool → Tape) (p : Bool → Digit) :=
  convert [1] [0] (behind ++ select (Echo.arm f p) ++ leftLink)

theorem ports (f : Bool → Tape) (p : Bool → Digit) (b : Bool) :
    Sends (Echo.middle b) front (inward b) [] ∧
    Sends (outward b) (rear f p) (Echo.next b (p b)) (f b) := by
  obtain ⟨x,y⟩ := gate b
  obtain ⟨a,z⟩ := connect (signal b) (admissible (!b))
  have west := (z.join x).thenRun (Sends.empty [0])
  have h := choose (signal b) (Echo.arm f p)
  rw [Echo.arm,show decide (signal b=0)=b by cases b <;> decide] at h
  have g := h.thenRun (realizes _ _ _ (by cases b <;> rfl))
  have east := ((y.thenRun (Sends.empty (Echo.after b))).join g).join
    (a.thenRun (Sends.empty [0,p b]))
  rw [List.nil_append,List.append_nil] at east
  exact ⟨(realizes [0,0] [1,0] _ rfl).thenRun west,
    (realizes [1] [0] _ rfl).thenRun east⟩

def surround (f : Bool → Tape) (p : Bool → Digit) (m : Nat) :=
  front ++ meter m ++ rear f p

theorem readout (f : Bool → Tape) (p : Bool → Digit) (b : Bool) (j : Nat) :
    Sends (Echo.middle b) (surround f p (address b j)) (Echo.next b (p b)) (f b) := by
  obtain ⟨a,z⟩ := ports f p b
  exact (a.join (test b j)).join z

theorem choose (f : Bool → Tape) (p : Bool → Digit) (n : Nat) (b : Bool) (j : Nat) :
    turns (board (packet n ++ surround f p (address b j)) 0) 10 =
      (⟨p b,packet n ++ f b⟩ : State) := by
  have c : Sends (Echo.middle b) [2] (Echo.middle b) [2] := by
    apply Reel.sound
    decide +revert +kernel
  have h := Sends.join (Scale.copies c n) (readout f p b j)
  have e : 0::Echo.next b (p b) = Echo.middle b ++ [p b] := by cases b <;> rfl
  have z := Scale.closes (p:=0) (q:=p b) (i:=Echo.middle b)
    (a:=packet n ++ surround f p (address b j)) ((congrArg (List.cons 0) h.1).trans e)
  rw [show (Echo.middle b).length=10 by cases b <;> rfl] at z
  exact z.trans (congrArg (fun u => (⟨p b,u⟩ : State)) h.2)

def incoming (t : Nat) := entering 0 ++ Tail.idle (3*t)
def passing (t : Nat) := leaving 0 ++ Tail.idle (3*t)
def ending (t : Nat) := (entering 0).tail ++ Tail.idle (3*t) ++ [0]

theorem timings (t : Nat) :
    (incoming t).length = 36+3*t ∧ (passing t).length = (heat (12+t)).length ∧
    (heat (12+t)).length = (ending t).length := by
  have e (m : Nat) : (heat m).length=3*m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have g : heat (m+1)=[4,4,4] ++ heat m := rfl
      rw [g,List.length_append,ih,show ([4,4,4] : Tape).length=3 from rfl]
      omega
  simp only [e,incoming,passing,ending,Tail.idle,List.length_replicate,List.length_append,
    show (entering 0).length=36 from rfl,show (leaving 0).length=36 from rfl,
    show (entering 0).tail.length=35 from rfl,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega,by omega⟩

def timed (t : Nat) (f : Bool → Tape) (p : Bool → Digit) : Pair :=
  ⟨convert (passing t) (heat (12+t)) front,convert (heat (12+t)) (ending t) (rear f p)⟩

theorem fill (t : Nat) (f : Bool → Tape) (p : Bool → Digit) (n m : Nat) :
    turns (board ((timed t f p).load (meter m)) (5*n+3)) (36+3*t) =
      board (packet n ++ surround f p (m+(12+t))) 0 := by
  obtain ⟨l,i,j⟩ := timings t
  have a : Sends (entering 0) (rep unit (5*n+3)) (leaving 0) (packet n) := by
    rw [Nat.add_comm,rep.add,rep.mul]
    exact (head 0).join (Scale.copies (Trio.body 0) n)
  have c := a.thenRun (Scale.copies (Tail.fixed (3*t)) n)
  have d := ((realizes _ _ front i).join (writes m (12+t))).join
    (realizes _ _ (rear f p) j)
  have h := c.join d
  have e : 0::ending t = incoming t ++ [0] := rfl
  have z := Scale.closes (p:=0) (q:=0) (i:=incoming t)
    (a:=(board ((timed t f p).load (meter m)) (5*n+3)).ones)
    ((congrArg (List.cons 0) h.1).trans e)
  rw [l] at z
  exact z.trans (congrArg (fun s => (⟨0,s⟩ : State)) h.2)

def seed (t : Nat) (f : Bool → Tape) (p : Bool → Digit) (n m : Nat) :=
  Trio.tape ((timed t f p).load (meter m)) (5*n+3)

theorem source (t : Nat) (f : Bool → Tape) (p : Bool → Digit)
    (n m : Nat) {b : Bool} {j : Nat} (e : m+(12+t) = address b j) :
    let a := seed t f p n m
    read a (stamp a (36+3*t+10)) = (⟨p b,packet n ++ f b⟩ : State) := by
  dsimp only
  rw [Fifo.exact,seed,Trio.tape,Energy.install]
  change turns (board _ _) _ = _
  rw [turns.add,fill,e,choose]

theorem sustain (t n m : Nat) {b : Bool} {j : Nat} (e : m+(12+t) = address b j) :
    let a := seed t command.rear command.cursor n m
    ∀k,read a (stamp a (36+3*t+10+12*k)) = showAt b n k := by
  have a := source t command.rear command.cursor n m e
  dsimp only at a ⊢
  rw [Fifo.exact] at a
  intro k
  rw [Fifo.exact,turns.add,a]
  exact sustained b n k

theorem reenter (t n m : Nat) (v : Tape) {b : Bool} {j : Nat}
    (e : m+(12+t) = address b j) :
    let a := seed t (fun c => Echo.resume [c] v) (fun _ => 3) n m
    read a (stamp a (36+3*t+10+55)) = Control.state [b] v n := by
  have a := source t (fun c => Echo.resume [c] v) (fun _ => 3) n m e
  dsimp only at a ⊢
  rw [Fifo.exact] at a
  rw [Fifo.exact,turns.add,a,Echo.rebuild]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Meter
