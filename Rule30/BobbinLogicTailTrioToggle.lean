import Rule30.BobbinLogicTailTrioSteering

/-! A computed digit writes and then steers a separate live counter.
The two new controller words and the rear cursor depend on the digit.
The old counter is carried literally through every arithmetic call. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering
open Drift (Sends)
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

structure Command where
  front : Bool → Tape
  rear : Bool → Tape
  cursor : Bool → Digit

def packet (n : Nat) := rep [2] n

theorem packetMap (n : Nat) :
    packet n = (List.replicate n true).map code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.map_cons,← ih]
    rfl

theorem packetWait (n : Nat) (w : Word) :
    Sends (trace w) (packet n) (trace w) (packet n) := by
  rw [packetMap]
  exact preserve _ _

def result (d : Command) (b : Bool) (n : Nat) : State :=
  ⟨d.cursor b,frame d.front d.rear b (packet n)⟩

def readout (d : Command) (n : Nat) :=
  input 1 d.front d.rear d.cursor (packet n)

theorem respond (d : Command) (b : Bool) (n : Nat) :
    turns (board (strip b ++ readout d n) 0) 9 = result d b n := by
  have a : Sends [1] (packet n) [1] (packet n) :=
    Scale.copies (u:=[2]) (v:=[2]) ⟨rfl,rfl⟩ n
  have e : Sends [1] (packet n) [1] ((List.replicate n true).map code) :=
    by rw [← packetMap];exact a
  have h := route 1 d.front d.rear d.cursor b e
  rw [← packetMap] at h
  exact h

def loader (d : Command) : Pair :=
  Control.stack (one remove)
    ⟨exposed 1 ++ later 1 (west 1 d.front), later 1 (east 1 d.cursor d.rear)⟩

theorem ready (d : Command) (b : Bool) (n : Nat) :
    turns (board ((loader d).load (packet n)) (digit (index b))) 100 =
      board (strip b ++ readout d n) 0 := by
  have h : Steps (fun _ => remove) 0 (digit (index b)) [b] 0 := by
    cases b
    · exact .step (b:=false) (x:=0) .done
    · exact .step (b:=true) (x:=0) .done
  have e : Sends (trace [b]) (exposed 1) (trace [b]) (strip b) := by
    rw [show trace [b]=mode b from List.append_nil _]
    have k := expose b 1
    rw [show rep (strip b) 1=strip b from List.append_nil _] at k
    exact k
  have c := (((e.join (deliver 1 (west 1 d.front) [b] rfl)).join (packetWait n [b])).join
    (deliver 1 (east 1 d.cursor d.rear) [b] rfl))
  rw [List.append_assoc (strip b),List.append_assoc (strip b)] at c
  rw [loader,Control.stackLoad]
  exact single (fun _ => remove) 0 h rfl c

def prepared (s : Program) (t m : Nat) (d : Command) (n : Nat) :=
  (merge m (program s t m) (loader d)).load (packet n)

def initial (s : Program) (t m : Nat) (d : Command) (n x : Nat) :=
  Trio.tape (prepared s t m d n) x

variable {s : Program} {t m x : Nat} {w : Word} {b : Bool}

theorem operate (d : Command) (n : Nat)
    (h : Steps s t x w (digit (index b))) (l : w.length=m) :
    turns (board (prepared s t m d n) x) (100*m+109) = result d b n := by
  have c := ((deliver m (loader d).west w l).join (packetWait n w)).join
    (deliver m (loader d).east w l)
  have e : turns (board (prepared s t m d n) x) (100*m) =
      board ((loader d).load (packet n)) (digit (index b)) := by
    rw [prepared,layout]
    exact works s t m h l c
  rw [turns.add,e,show 109=100+9 from rfl,turns.add,ready,respond]

theorem source (d : Command) (n : Nat)
    (h : Steps s t x w (digit (index b))) (l : w.length=m) :
    let a := initial s t m d n x
    read a (stamp a (100*m+109)) = result d b n := by
  dsimp only
  rw [Fifo.exact,initial]
  have e (v : Tape) (z : Nat) : scan 0 (Trio.tape v z)=board v z := Energy.install _ _
  rw [e]
  exact operate d n h l

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering
