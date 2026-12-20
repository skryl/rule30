import Rule30.BobbinLogicTailCode

/-!
Popping a header selects a data call or a change of stacks. The end
case can instead consume a lone pending marker and halt the five-rule
source. All four paths close at write cursor three.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
open Drift (Sends realizes convert)
open Ages (units digit)
set_option Elab.async false
set_option maxRecDepth 12000

def command (empty b : Bool) (p : Digit) : Tape :=
  if b then idle 75
  else if empty then [2,p] ++ idle 73
  else idle 67 ++ Ages.suffix

def inlet (empty b : Bool) := Memory.pulse b ++ command empty b 0
def outlet (empty b : Bool) := Memory.pulse b ++ command empty b 3

theorem through (empty : Bool) (y : Nat) :
    Sends (inlet empty true) (Reel.ticks 2 y) (outlet empty true) (Reel.ticks 2 y) := by
  have p : Sends (Memory.pulse true) [2] (Memory.pulse true) [2] := ⟨rfl,rfl⟩
  exact Reel.copies (p.thenRun (fixed 75)) y

theorem shift (y : Nat) :
    Sends (inlet false false) (Reel.ticks 2 y) (outlet false false) (units y) := by
  have p : Sends (Memory.pulse false) [2] (Memory.pulse false) [2] := ⟨rfl,rfl⟩
  exact Scale.copies (p.thenRun ((fixed 67).thenRun Ages.grows)) y

theorem clear :
    Sends (inlet true false) (Reel.ticks 2 3) (outlet true false) [] := by
  apply Reel.sound
  decide +kernel

def print (empty b : Bool) (onData onEnd : Program) : Program :=
  if b then onData
  else if empty then ⟨[],[]⟩
  else ⟨[],onEnd.middle ++ Reel.ticks 2 3 ++ onEnd.last⟩

def Guard (empty : Bool) (c onData onEnd : Program) :=
  ∀b, Sends (output b 0) c.middle (inlet empty b) (print empty b onData onEnd).middle ∧
    Sends (outlet empty b) c.last (finalPhase b 0) (print empty b onData onEnd).last

def guard (empty : Bool) (onData onEnd : Program) : Program :=
  ⟨Ages.left ++ Memory.pair fun b =>
    convert (post b 0) (command empty b 0) (print empty b onData onEnd).middle,
    (Memory.pair fun b =>
      convert (command empty b 3) (close b 0) (print empty b onData onEnd).last) ++ Ages.right⟩

theorem checked (e : Bool) (u v : Program) : Guard e (guard e u v) u v := by
  intro b
  have m := (Ages.enter b).join (Memory.choose b fun d =>
    convert (post d 0) (command e d 0) (print e d u v).middle)
  have t := (Memory.choose b fun d =>
    convert (command e d 3) (close d 0) (print e d u v).last).join (Ages.leave b)
  rw [List.append_nil] at t
  exact ⟨m.thenRun (realizes _ _ _ (by cases b <;> cases e <;> rfl)),
    t.thenRun (realizes _ _ _ (by cases b <;> cases e <;> rfl))⟩

variable {e : Bool} {c u v : Program}

theorem Guard.send (h : Guard e c u v) {b : Bool} {y : Nat} {w : Tape}
    (s : Sends (inlet e b) (Reel.ticks 2 y) (outlet e b) w) (x : Nat) :
    let r := print e b u v
    turns (loaded c (5*x+digit b) y) 81=⟨3,units x ++ r.middle ++ w ++ r.last⟩ := by
  obtain ⟨k,l⟩ := h b
  have g := (((pop b 0 x).join k).join s).join l
  have z := Scale.closes (p:=3) (q:=3) (i:=input b 0)
    (a:=units (5*x+digit b) ++ c.middle ++ Reel.ticks 2 y ++ c.last)
    (by rw [g.1];exact cycle b 0)
  rw [g.2,length] at z
  exact z

theorem Guard.read (h : Guard e c u v) (x y : Nat) :
    turns (loaded c (5*x+1) y) 81=loaded u x y :=
  h.send (through e y) x

theorem Guard.change (h : Guard false c u v) (y : Nat) :
    turns (loaded c 3 y) 81=loaded v y 3 := by
  have g := h.send (shift y) 0
  simpa only [print, Bool.false_eq_true, if_false, loaded, List.append_assoc,
    show units 0=[] by rfl,List.nil_append] using g

theorem Guard.halt (h : Guard true c u v) :
    turns (loaded c 3 3) 81=⟨3,[]⟩ :=
  h.send clear 0

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
