import Rule30.BobbinLogicReturnPressureShort
import Rule30.BobbinLogicTailCode

/-! A pair of shared controls drives all three phase histories.
Each incoming control is spent. The three replacement pairs are free,
with an independent pair for the empty-stack branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
open Drift (Sends convert realizes)
open Tail (Program)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def before : Mode → Tape
  | some false => [1,3,1,1,0,0,2]
  | some true => [1,4,3,2,2,1,1]
  | none => [1,1,4,3,1,0,2]

def after : Mode → Tape
  | some false => [0,3,4,1,3,4,4]
  | some true => [0,4,0,3,1,1,2]
  | none => [3,0,4,4,3,0,1]

def early : Mode → Tape
  | some false => [0,4,4,4,4,4,4,4,4,4,4,4,1,3,3,0,4,4,1,2,0,4,4,1,1]
  | some true => [4,3,3,4,4,4,4,4,1,0,4,4,4,4,4,1,1,0,0,0,0]
  | none => [2,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def late : Mode → Tape
  | some false => [4,4,4,4,4,4,4,4,4,4,4,1,0,1,4,4,4,1,4,4,4,4,1,0]
  | some true => [1,3,4,4,4,4,4,1,2,3,3,4,4,4,1,0,0,0,0,0]
  | none => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def launch : Tape := [3,3,3,0,3,3,3,3,0,3,0,0,0,3,3,3,0,3,3,0,3,3,0,3,3,3,0,3,0,3,0,0,0,3,3,3,3,0,0,3,0,3,0,3,3,0,3,3,3]
def land : Tape := [3,3,3,0,3,3,3,0,3,3,3,0,3,3,3,3,0,0,3,3,3,3,0,3,3,0,0,3,3,0,0,0,3,3,0,3,3,3,3,0,3,3,3,3,0,3,0,3,3,0,3,3,3,0,3,3,3,0,3,3]
def enterData : Tape := [1,1,3,3,1,1,3,1,3,1,3,1,3,3,3,3,1,1,1,3,3,3,1,1,1,3,1,3,3,3,3,1,3,3,1,1,3,1,1,3,3,3,1,3,3,3,3,1,3,1,3,3,1,3,3,3,1,1,1,3,3,3,1,3,1,3,1,1,1,1,3,1,1,3,1,1,3,3,3,1,1,3,1,3,1,1,1,3,3,1,3,3,1,1,1,3,1]
def enterEmpty : Tape := [0,0,1,1,1,0,2,1,0,0,0,0,2,2,1]
def leaveData : Tape := [3,3,1,1,3,3,3,3,1,1,3,1,1,1,3,1,1,1,3,3,3,3,1,1,1,3,1,1,3,3,3,3,1,1,3,1,3,3,3,3,1,3,3,3,3,1,3,1,1,1,3,3,3,1,1,1,3,3,1,3,3]
def leaveEmpty : Tape := [0,0,4,4,3,3,1,1,4,2,4,1,1,0,0]

theorem opened (m : Mode) :
    Sends (active m) launch (Tail.Triple.first m ++ before m ++ early m) [] := by
  apply Reel.sound
  cases m with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem final (m : Mode) :
    Sends (Tail.Triple.first m ++ after m ++ late m) land (start m).tail [] := by
  apply Reel.sound
  cases m with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

def enter := Tail.Direct.bundle enterData enterEmpty
def leave := Tail.Direct.bundle leaveData leaveEmpty

theorem enters (m : Mode) :
    Sends (Tail.Triple.first m ++ before m) enter (Tail.Triple.path m) [] := by
  rw [Tail.Direct.path]
  cases m with
  | none =>
    have z : Sends (before none) enterEmpty (Tail.Direct.service none) [] := by
      apply Reel.sound
      decide +kernel
    exact (Tail.Direct.endOnly _ _).thenRun z
  | some b =>
    have z : Sends (before (some b)) (Tail.Direct.normalize enterData)
        (Tail.Direct.service (some b)) [] := by
      apply Reel.sound
      cases b <;> decide +kernel
    exact (Tail.Direct.pair b _ _).thenRun z

theorem leaves (m : Mode) :
    Sends (Tail.Triple.path m) leave (Tail.Triple.first m ++ after m) [] := by
  rw [Tail.Direct.path]
  cases m with
  | none =>
    have z : Sends (Tail.Direct.service none) leaveEmpty (after none) [] := by
      apply Reel.sound
      decide +kernel
    exact (Tail.Direct.endOnly _ _).thenRun z
  | some b =>
    have z : Sends (Tail.Direct.service (some b)) (Tail.Direct.normalize leaveData)
        (after (some b)) [] := by
      apply Reel.sound
      cases b <;> decide +kernel
    exact (Tail.Direct.pair b _ _).thenRun z

def left := launch ++ enter
def right := leave ++ land
def source (m : Mode) (q : Nat) := early m ++ delay q ++ finish m
def sink (m : Mode) (q : Nat) := late m ++ delay q ++ finish m ++ [3]

theorem joinLeft (m : Mode) (q : Nat) :
    Sends (output m q) left (Tail.Triple.path m ++ source m q) [] := by
  have u := (opened m).join ((enters m).thenRun (Sends.empty (early m)))
  have k := (u.thenRun (Sends.empty (delay q))).thenRun (Sends.empty (finish m))
  simpa only [output,left,source,List.append_assoc,List.append_nil] using k

theorem joinRight (m : Mode) (q : Nat) :
    Sends (Tail.Triple.path m ++ sink m q) right (exit m q) [] := by
  have u := ((leaves m).thenRun (Sends.empty (late m))).join (final m)
  have k := ((u.thenRun (Sends.empty (delay q))).thenRun (Sends.empty (finish m))).thenRun
    (Sends.empty [3])
  simpa only [right,sink,exit,List.append_assoc,List.append_nil] using k

theorem fits (m : Mode) {q n : Nat} (h : 37*n≤28+2*q) :
    (source m q).length=(window m q n).length ∧
    (window m q n).length=(sink m q).length := by
  have a : (early m).length+(finish m).length=28 ∧
      (late m).length+(finish m).length=27 := by
    cases m with
    | none => exact ⟨rfl,rfl⟩
    | some b => cases b <;> exact ⟨rfl,rfl⟩
  have g : (window m q n).length=28+2*q := by
    cases m <;> simp only [window,List.length_append,Tail.width,Tail.idle,
      List.length_replicate,show grow.length=21 by rfl] <;> omega
  simp only [source,sink,List.length_append,List.length_cons,List.length_nil,
    delay,List.length_replicate,g]
  omega

def Works (q : Nat) (n : Mode → Nat) (c : Program) (f : Mode → Program) :=
  ∀m, Sends (output m q) c.middle (passive m q (n m)) (f m).middle ∧
      Sends (passive m q (n m)) c.last (exit m q) (f m).last

def compile (q : Nat) (n : Mode → Nat) (f : Mode → Program) : Program :=
  ⟨left ++ Tail.Triple.dispatch fun m => convert (source m q) (window m q (n m)) (f m).middle,
    (Tail.Triple.dispatch fun m => convert (window m q (n m)) (sink m q) (f m).last) ++ right⟩

theorem ready {q : Nat} {n : Mode → Nat} (h : ∀m,37*n m≤28+2*q) (f : Mode → Program) :
    Works q n (compile q n f) f := by
  intro m
  obtain ⟨a,b⟩ := fits m (h m)
  have u := Tail.Triple.choose m fun d => convert (source d q) (window d q (n d)) (f d).middle
  have v := Tail.Triple.choose m fun d => convert (window d q (n d)) (sink d q) (f d).last
  have z := (v.thenRun (realizes _ _ _ b)).join (joinRight m q)
  rw [List.append_nil] at z
  exact ⟨(joinLeft m q).join (u.thenRun (realizes _ _ _ a)),z⟩

def loaded (c : Program) (x y : Nat) : State :=
  ⟨3,rep unit x ++ c.middle ++ Reel.ticks 2 y ++ c.last⟩

theorem run {q : Nat} {n : Mode → Nat} {c : Program} {f : Mode → Program}
    (h : Works q n c f) (m : Mode) (x y : Nat) :
    turns (loaded c (count m x) y) (41+2*q) =
      ⟨3, (rep unit (if m.isSome then x else 0) ++ (f m).middle ++
        spare m (n m) y ++ (f m).last)⟩ := by
  obtain ⟨a,b⟩ := h m
  have z := (((pop m q x).join a).join (push m q (n m) y)).join b
  have e := Scale.closes (p:=3) (q:=3) (i:=input m q)
    (a:=rep unit (count m x) ++ c.middle ++ Reel.ticks 2 y ++ c.last)
    (by rw [z.1];exact closed m q)
  rw [z.2,duration] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
