import Rule30.TrackSpoolSpindleBurstGate

/-!
The first part is the header. Every subsequent part handles one
payload bit. The observer scans a fixed number of dates, keeping
literal eight-site words with exactly one live command site. An
active lane supplies four literal final zeros from the header.
The next X words have already been emitted on this same orbit.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter printed)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxHeartbeats 4000000

def body (live keep : Bool) : Word → List Part
  | [] => []
  | c::cs => parts (some c) live keep++body live keep cs

def program (live keep : Bool) (P : Word) :=
  parts none live keep++body live keep P

def stream (f : Row → Int → Word) (x : Row) (j : Int) : Nat → Word
  | 0 => []
  | n+1 => f x j++stream f (frame x 24) (j-39) n

def spotY (x : Row) (j : Int) := readY (frame x 7) (j-14)
def spotZ (x : Row) (j : Int) := readZ (frame x 17) (j-27)
def ending (x : Row) (j : Int) :=
  if x (j+6) ^^ x (j+7) then paper (frame x 7) (j-14) 4 else []
def Ytape (x : Row) (j : Int) (n : Nat) :=
  stream spotY x j (n+1)++ending x j
def Ztape (x : Row) (j : Int) (n : Nat) :=
  stream spotZ x j (n+1)

def capture (P : Word) (a : Bool) :=
  (Track.emit P a).flatMap chunk++Weave.record none
def result (P : Word) (a : Bool) := Weave.input (Track.emit P a)

theorem bodyWidth (live keep : Bool) (P : Word) :
    StripPlan.width (body live keep P)=39*P.length := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    rw [body,StripPlan.width_append,ih,List.length_cons,
      show StripPlan.width (parts (some c) live keep)=39 by rfl]
    omega

theorem length (live keep : Bool) (P : Word) :
    StripPlan.width (program live keep P)=39*(P.length+1) := by
  rw [program,StripPlan.width_append,bodyWidth,
    show StripPlan.width (parts none live keep)=39 by rfl]
  omega

variable {x : Row} {j : Int} {a : Symbol} {keep : Bool} {P : Word}

theorem sweep (h : Letter x j (a.map Bool.not))
    (s : StripPlan.Ready x j (body a.isSome keep P)) :
    stream spotY x j P.length=(if a=some true then P.flatMap chunk else []) ∧
    stream spotZ x j P.length=(if a=some true ∧ keep then Weave.input P else []) := by
  induction P generalizing x j with
  | nil => simp [stream,Weave.input]
  | cons c cs ih =>
    rw [body] at s
    obtain ⟨y,z,d,g⟩ := runPart (a:=a) (c:=some c) h s
    obtain ⟨u,v⟩ := ih d g
    rw [List.length_cons,stream,stream,u,v,spotY,spotZ,y.read,z.read]
    cases a with
    | none => cases keep <;> constructor <;> rfl
    | some b =>
      cases b <;> cases keep <;> simp [printed,accept,emit,Weave.input,input]

theorem high (h : Letter x j a)
    (s : StripPlan.Ready x j (program a.isSome keep P)) :
    Ytape x j P.length=printed (capture P) a ∧
    Ztape x j P.length=printed (result P) (accept a keep) := by
  rw [program] at s
  obtain ⟨y,z,d,g⟩ := runPart (a:=a) (c:=none) h s
  obtain ⟨u,v⟩ := sweep d g
  have l : x (j+6)=(Pass.ink a).testBit 6 := h 6 (by decide)
  have highBit : x (j+7)=(Pass.ink a).testBit 7 := h 7 (by decide)
  rw [Ytape,Ztape,stream,stream,u,v,spotY,spotZ,y.read,z.read,ending,l,highBit,y.stop]
  cases a with
  | none => cases keep <;> constructor <;> rfl
  | some b =>
    cases b <;> cases keep <;>
      simp [printed,capture,result,Track.emit,accept,emit,Pass.ink,letter,Weave.input] <;> decide

theorem writing (P : Word) (a : Bool) :
    capture P a=Weave.middle ((Track.machine P).compile.write true a) := by
  have g : (Track.machine P).compile.write true a=
      (Track.emit P a).map some++[none] := by
    change (Track.emit P a).map some++[none]++[]++[]=_
    simp
  rw [g,Weave.middle,List.flatMap_append,List.flatMap_map,capture]
  simp [chunk]
  rfl

end Rule30.TrackSpool.Spindle.Burst
