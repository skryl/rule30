import Rule30.CopperChimeProgram

/-! Both reproducing writes and all interior states use ordinary cyclic tag transitions. The unread suffix of the current letter is followed only by whole codewords. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def bridge : Cell → Word
  | none => [false,true,true,false,false,false]
  | some false => [true,false,true,false,false,false]
  | some true => [true,false,false,false,false,false]

def early (j : Nat) : Cell → Tape
  | none => [none]
  | some b => Siren.active p j b

theorem middle (j : Nat) (a : Cell) (u : Tape) :
    after (packet p j (a::u)) 6=
      cfg p (command j) (bridge a++spell (u++early p j a)) := by
  have b : rule p ((block j)%span p)=spell (Siren.active p j true) := slot p j 2 (by decide)
  have c : rule p ((block j+1)%span p)=[] := slot p j 3 (by decide)
  have d : rule p ((block j+3)%span p)=letter none := slot p j 5 (by decide)
  have e : rule p ((block j+4)%span p)=[] := slot p j 6 (by decide)
  have f : rule p ((block j+5)%span p)=[] := slot p j 7 (by decide)
  cases a with
  | none =>
    change after (cfg p (block j) (false::true::false::true::true::true::
      (bridge none++spell u))) 6=_
    rw [six,c,d,e,f]
    simp [join,early,spell,block,command]
  | some t =>
    cases t with
    | false =>
      change after (cfg p (block j) (false::true::false::false::true::false::
        (bridge (some false)++spell u))) 6=_
      rw [six,c,e]
      simp [early,show Siren.active p j false=[] from rfl,block,command]
    | true =>
      change after (cfg p (block j) (true::false::false::false::false::false::
        (bridge (some true)++spell u))) 6=_
      rw [six,b]
      simp [join,early,block,command]

theorem cycle (j : Nat) (a : Cell) (u : Tape) :
    after (packet p j (a::u)) 12=packet p (j+1) (u++Siren.write p j a) := by
  have b : rule p ((command j)%span p)=[] := slot p j 8 (by decide)
  have c : rule p ((command j+1)%span p)=letter none := slot p j 9 (by decide)
  have d : rule p ((command j+2)%span p)=[] := slot p j 10 (by decide)
  have e : command j+6=block (j+1) := by unfold command block;omega
  rw [show (12:Nat)=6+6 from rfl,add,middle]
  cases a with
  | none =>
    change after (cfg p (command j) (false::true::true::false::false::false::
      spell (u++[none]))) 6=_
    rw [six,c,d,e]
    simp [packet,Siren.write,join,spell]
  | some t =>
    cases t with
    | false =>
      change after (cfg p (command j) (true::false::true::false::false::false::
        spell (u++Siren.active p j false))) 6=_
      rw [six,b,d,e];simp [packet,Siren.write]
    | true =>
      change after (cfg p (command j) (true::false::false::false::false::false::
        spell (u++Siren.active p j true))) 6=_
      rw [six,b,e];simp [packet,Siren.write]

theorem interior (j : Nat) (a : Cell) (u : Tape) (d : Nat) (l : d≤12) :
    ∃ z, after (packet p j (a::u)) d=
      cfg p (block j+d) ((letter a).drop d++spell z) := by
  induction d with
  | zero => exact ⟨u,rfl⟩
  | succ d ih =>
    obtain ⟨z,h⟩ := ih (by omega)
    have k : d<(letter a).length := by rw [length];omega
    rw [add,h,List.drop_eq_getElem_cons k,List.cons_append]
    obtain ⟨t,e⟩ := image p ((block j+d)%span p) ((letter a)[d])
    refine ⟨z++t,?_⟩
    have one (s : Config (program p)) : after s 1=CTS.next s := rfl
    rw [one,step,e,List.append_assoc,join,Nat.add_assoc]

end Rule30.Copper.Chime
