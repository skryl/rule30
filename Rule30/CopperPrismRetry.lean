import Rule30.CopperPrismRead

/-! The flag has two real writes. Its own children reappear in queue order. Every earlier 0110 on this orbit consists of four actual raw samples and finishes silently, even in the diagnostic copy. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
open CopperGuard.Two (hitAt)
variable (j : Nat)
local notation "q" => socket p w j
local notation "v" => input w
theorem written (i : Nat) {u : Tape} (h : stream p w i=none::u) :
    let a := spell (u++[none])
    let b := spell (u++[none,none])
    current p w (command i)=cfg p (command i) (false::true::true::false::a) ∧
      current p w (command i+1)=cfg p (command i+1) (true::true::false::a) ∧
      current p w (command i+2)=cfg p (command i+2) (true::false::b) ∧
      current p w (command i+3)=cfg p (command i+3) (false::b) := by
  have start : current p w (command i)=cfg p (command i)
      (false::true::true::false::spell (u++[none])) := by
    rw [command,transition,show current p w (8*i)=block p i (none::u)
      from packetAt p w h,contact];rfl
  have move (k : Nat) : current p w (k+1)=CTS.next (current p w k) := successor _ _ _
  have z : rule p ((command i+1)%span p)=letter none := slot p i 5 (by decide)
  have y : rule p ((command i+2)%span p)=[] := slot p i 6 (by decide)
  have next : current p w (command i+1)=cfg p (command i+1)
      (true::true::false::spell (u++[none])) := by
    rw [move,start,step];simp
  have both : current p w (command i+2)=cfg p (command i+2)
      (true::false::spell (u++[none,none])) := by
    rw [move (command i+1),next,step,z]
    simp [join,spell]
  exact ⟨start,next,both,by rw [move (command i+2),both,step,y];simp⟩

theorem children (i : Nat) {u : Tape} (h : stream p w i=none::u) :
    ∃z, stream p w (i+1+u.length)=none::none::z ∧
      stream p w (i+1+u.length+1)=none::(z++[none,none]) := by
  have a : stream p w (i+1)=u++[none,none] := by rw [stream,h,pop,Siren.write]
  obtain ⟨z,g⟩ := pass p w u _ _ a
  exact ⟨z,g,by rw [stream,g];rfl⟩

def observed (i : Nat) :=
  let d := command i
  [sample p w j d,sample p w j (d+1),sample p w j (d+2),sample p w j (d+3)]

theorem four {i : Nat} (l : i<j) (h : Mark p w i) :
    observed p w j i=Flag.mark := by
  obtain ⟨u,z⟩ := h
  obtain ⟨a,b,c,d⟩ := written p w i z
  have e : command i+3<command j := by unfold command;omega
  dsimp only [observed]
  rw [measured _ _ _ _ (by omega),measured _ _ _ _ (by omega),
    measured _ _ _ _ (by omega),measured _ _ _ _ (by omega),a,b,c,d]
  rfl

theorem missed {i : Nat} (l : i<j) (a : Mark p w i) (h : Mark p w j) :
    observed p w j i=Flag.mark ∧
      (q).time v (command i+3)<(q).tick ∧
      ∀ t≤(q).time v (command i+3), ¬Watched.alarm.fires (run (x p w j) t) ∧
        edited p w j t=run (x p w j) t := by
  have z := scheduled p w j h
  have e : command i+3<(q).command := by change command i+3<command j;unfold command;omega
  have g := (q).earlier v (j:=(q).command) (fun k y => z.1 k (by omega)) e
  rw [((q).event z).2.1] at g
  exact ⟨four p w j l a,g,fun t b => ⟨(first p w j h).2 t (by unfold Socket.due;omega),
    intact p w j t (by omega)⟩⟩

end Rule30.Copper.Prism
