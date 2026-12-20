import Rule30.BobbinLogicReturnPressureShortCode

/-! When a data digit is present, a six-sweep selector suffices.
This leaves 37 sweeps for the single-digit pending-stack push. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short.Pair
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends convert realizes)
open Tail (Program)
set_option Elab.async false
set_option maxRecDepth 16000

def first : Tape := [3,1,4,3,1,0,1,1,0,2,2,0,0,0,2,2,3,3,1,1,4,1,1,1,1,4,0,1,1,1,1,0,1,1,1,4,0,3,3,4,0,0,0,0,1,0,0,0,0]
def last : Tape := [0,2,2,2,2,1,1,1,4,2,4,0,0,1,2,1,1,1,1,0,0,0,4,3,1,2,2,0,0,0,2,2,2,0,3,0,0]

def up (b : Bool) := (active (some b)).take 6
def down (b : Bool) := (start (some b)).tail.take 6

theorem launch (b : Bool) : Sends (up b) first (Memory.pulse b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem land (b : Bool) : Sends (Memory.pulse b) last (down b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

def room (b : Bool) (q : Nat) :=
  (active (some b)).drop 6 ++ delay q ++ finish (some b)
def endAt (b : Bool) (q : Nat) :=
  (start (some b)).tail.drop 6 ++ delay q ++ finish (some b) ++ [3]
def slot (q n : Nat) := Tail.shifts n ++ Tail.idle (35+2*q-37*n)
def cost (w : Bool → Word) :=
  (37*max (w false).length (w true).length + 1 - 35)/2
def time (w : Bool → Word) := 41+2*cost w

theorem one (w : Bool → Word) (h : max (w false).length (w true).length=1) :
    time w=43 := by rw [time,cost,h]

theorem lengths (b : Bool) {q n : Nat} (h : 37*n≤35+2*q) :
    (room b q).length=(slot q n).length ∧ (slot q n).length=(endAt b q).length := by
  have u : ((active (some b)).drop 6).length+(finish (some b)).length=35 ∧
      ((start (some b)).tail.drop 6).length+(finish (some b)).length=34 := by
    cases b <;> exact ⟨rfl,rfl⟩
  simp only [room,endAt,slot,Tail.width,Tail.idle,delay,List.length_append,List.length_cons,
    List.length_nil,List.length_replicate]
  omega

def packet (q : Nat) (n : Bool → Nat) (f : Bool → Program) : Program :=
  ⟨first ++ Memory.pair fun b => convert (room b q) (slot q (n b)) (f b).middle,
   (Memory.pair fun b => convert (slot q (n b)) (endAt b q) (f b).last) ++ last⟩

theorem through (b : Bool) (q n y : Nat) :
    Sends (Memory.pulse b ++ slot q n) (Reel.ticks 2 y) (Memory.pulse b ++ slot q n)
      (Reel.ticks 2 (5^n*y)) := by
  have s : Sends (Memory.pulse b) [2] (Memory.pulse b) [2] := by cases b <;> exact ⟨rfl,rfl⟩
  have t := (Tail.scaled n).thenRun (Reel.copies (Tail.fixed (35+2*q-37*n)) (5^n))
  rw [Reel.ticks,Reel.ticks,Action.rep.mul]
  exact Scale.copies (s.thenRun t) y

theorem run {q : Nat} {n : Bool → Nat} (h : ∀b,37*n b≤35+2*q)
    (f : Bool → Program) (b : Bool) (x y : Nat) :
    turns (loaded (packet q n f) (5*x+digit b) y) (41+2*q) =
      ⟨3,Action.rep unit x ++ (f b).middle ++ Reel.ticks 2 (5^(n b)*y) ++ (f b).last⟩ := by
  obtain ⟨g,k⟩ := lengths b (h b)
  have l := (launch b).join (Memory.choose b fun a =>
    convert (room a q) (slot q (n a)) (f a).middle)
  have r := (Memory.choose b fun a =>
    convert (slot q (n a)) (endAt a q) (f a).last).join (land b)
  rw [List.append_nil] at r
  have a := l.thenRun (realizes _ _ _ g)
  have d := r.thenRun (realizes _ _ _ k)
  rw [show up b ++ room b q=output (some b) q by
    simp only [up,room,output,←List.append_assoc,List.take_append_drop]] at a
  rw [show down b ++ endAt b q=exit (some b) q by
    simp only [down,endAt,exit,←List.append_assoc,List.take_append_drop]] at d
  have z := (((pop (some b) q x).join a).join (through b q (n b) y)).join d
  have e := Scale.closes (p:=3) (q:=3) (i:=input (some b) q)
    (a:=(loaded (packet q n f) (5*x+digit b) y).ones)
    (by change 3::Action.act _ _=_; exact (congrArg (List.cons 3) z.1).trans (closed _ _))
  rw [duration] at e
  exact e.trans (congrArg (fun s => (⟨3,s⟩ : State)) z.2)

def plan (w : Bool → Word) (f : Bool → Program) :=
  packet (cost w) (fun b => (w b).length) fun b => result w f [] (some b)

theorem consume (w : Bool → Word) (f : Bool → Program) (b : Bool) (x y : Word) :
    turns (board (plan w f) (b::x) y) (time w) = board (f b) x (y++w b) := by
  have h : ∀b,37*(w b).length≤35+2*cost w := by
    intro d; cases d <;> unfold cost <;> omega
  have z := run (n:=fun d => (w d).length) h (fun d => result w f [] (some d)) b
    (number x) (number y.reverse)
  rw [board,board,List.reverse_append,append,List.length_reverse]
  simpa only [plan,loaded,number,time,result,Reel.ticks_add,List.append_assoc] using z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short.Pair
