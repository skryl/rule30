import Rule30.ForwardPulseRun

/-!
An optional second pair removes the support measurement. It pops
initial letters on the same orbit without scheduling any appends.
The first empty report returns the current timing unit. All motion
uses the same local pulse sensor as the main reader.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel code install production limit)
open Pulse (Word)
open CTS (Program)
open ForwardDelay (beat nextBeat view along)

def pop (b : Bool) (U : Nat) := (if b then 1 else 3)*U

def coast (b : Bool) (U : Nat) := (if b then 94 else 96)*U

structure Scout where
  front : Nat
  scene : Row

def Scout.reading (s : Scout) := sense s.front s.scene

def Scout.advance (s : Scout) (b : Bool) : Scout :=
  ⟨8*s.front,frame s.reading.scene (coast b s.front)⟩

def seek : Scout → Nat → Option Nat
  | s,0 => if s.reading.value.isNone then some s.front else none
  | s,k+1 =>
    match s.reading.value with
    | none => some s.front
    | some b => seek (s.advance b) k

def scout (P : Nat) (x : Row) : Scout :=
  ⟨P,view x (opening 0 P) (-2)⟩

def sweep (p : Program) (k : Nat) (w : Word) : Scout :=
  ⟨beat p (3*k),(event p k 0 w).scene⟩

theorem dropped (p : Program) (j : Nat) (b : Bool) (w : Word) :
    frame (install p j (b::w)) (pop b (beat p j))=install p (j+3) w := by
  have h := (panel p).advance j b w
  have z : (panel p).P*Queue.skip j b=pop b (beat p j) := by
    cases b
    · rw [Queue.skip,if_neg (by decide),Nat.mul_add,←beat,←beat,ForwardDelay.twiceBeat]
      simp [pop]
      omega
    simp [Queue.skip,pop,beat]
  rw [Queue.Panel.after,z] at h
  exact h

theorem coastTime (b : Bool) (U : Nat) :
    closing 0 U+coast b U=pop b U+opening 0 (8*U) := by
  cases b <;> simp [closing,coast,pop,opening] <;> omega

theorem follow (p : Program) (j : Nat) (b : Bool) (w : Word) (i : Int) :
    frame (view (install p j (b::w)) (closing 0 (beat p j)) i) (coast b (beat p j))=
      view (install p (j+3) w) (opening 0 (beat p (j+3))) i := by
  rw [along,coastTime,←revert,dropped,nextBeat]

theorem moving (p : Program) (k : Nat) (b : Bool) (w : Word) :
    (sweep p k (b::w)).advance b=sweep p (k+1) w := by
  rw [sweep,Scout.advance,Scout.reading]
  simp only [event,full p (3*k) 0 b w (position p k),follow,sweep,Nat.mul_succ,
    nextBeat,anchor,show base p (k+1)=(panel p).distance (3*k+3)/2 from rfl]

theorem result (p : Program) (k : Nat) (w : Word) (r : Nat) :
    seek (sweep p k w) r=
      if w.length≤r then some (beat p (limit (3*k) w)) else none := by
  have peek (k : Nat) (w : Word) : (sweep p k w).reading.value=w.head? := head p k 0 w
  induction r generalizing k w with
  | zero =>
    rw [seek,peek]
    cases w <;> simp [sweep,limit]
  | succ r ih =>
    rw [seek,peek]
    cases w with
    | nil => simp [sweep,limit]
    | cons b w =>
      dsimp only [List.head?]
      simp only [moving,ih,Nat.mul_succ,Queue.consLimit,List.length_cons,Nat.succ_le_succ_iff]

theorem measured (p : Program) (w : Word) (r : Nat) :
    seek (scout (panel p).P ((code p).row w)) r=
      if w.length≤r then some (beat p (limit 0 w)) else none := by
  have e : scout (panel p).P ((code p).row w)=sweep p 0 w := by
    have h : (panel p).source= -2 := rfl
    simp [scout,sweep,event,base,rail,h,beat,Queue.encoded]
  rw [e,result]

end Rule30.ForwardPulse
