import Rule30.CopperPrismCode

/-! The tap at offset four is low exactly on a flag. A full block performs the very same write as Compass Siren, including both regenerated copies. -/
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
def bit : Cell → Bool
  | none => false
  | some _ => true

def bridge : Cell → Word
  | none => Flag.mark
  | some _ => [true,false,true,false]

variable (p : Target) (j : Nat)
def early : Cell → Tape
  | none => [none]
  | some b => Siren.active p j b

theorem quartet (k : Nat) (a b c d : Bool) (v : Word) :
    after (cfg p k (a::b::c::d::v)) 4=
      cfg p (k+4)
        ((((v++(if a then rule p (k%span p) else []))++
              (if b then rule p ((k+1)%span p) else []))++
              (if c then rule p ((k+2)%span p) else []))++
              (if d then rule p ((k+3)%span p) else [])) := by
  change CTS.next (CTS.next (CTS.next (CTS.next (cfg p k _))))=_
  simp only [step,List.cons_append]

theorem contact (u : Tape) (a : Cell) :
    after (block p j (a::u)) 4=
      cfg p (8*j+4) (bridge a++spell (u++early p j a)) := by
  have z : rule p (8*j%span p)=[] := slot p j 0 (by decide)
  have x : rule p ((8*j+1)%span p)=spell (Siren.active p j true) := slot p j 1 (by decide)
  have y : rule p ((8*j+2)%span p)=[] := slot p j 2 (by decide)
  have t : rule p ((8*j+3)%span p)=letter none := slot p j 3 (by decide)
  rw [block,spell,join]
  cases a with
  | none =>
    change after (cfg p (8*j) (false::false::false::true::(bridge none++spell u))) 4=_
    rw [quartet,t];simp [early,spell]
  | some b =>
    change after (cfg p (8*j) (b::b::true::false::(bridge (some b)++spell u))) 4=_
    rw [quartet,z,x,y]
    cases b <;> simp [early,List.append_assoc,show Siren.active p j false=[] from rfl,spell]

theorem cycle (u : Tape) (a : Cell) :
    after (block p j (a::u)) 8=block p (j+1) (u++Siren.write p j a) := by
  rw [show (8:Nat)=4+4 from rfl,add,contact]
  have z : rule p ((8*j+4)%span p)=[] := slot p j 4 (by decide)
  have x : rule p ((8*j+4+1)%span p)=letter none := slot p j 5 (by decide)
  have y : rule p ((8*j+4+2)%span p)=[] := slot p j 6 (by decide)
  have t : rule p ((8*j+4+3)%span p)=[] := slot p j 7 (by decide)
  have g : 8*j+4+4=8*(j+1) := by omega
  cases a with
  | none =>
    change after (cfg p (8*j+4) (false::true::true::false::spell (u++[none]))) 4=_
    rw [quartet,x,y,g,block,Siren.write]
    simp [join,spell,List.append_assoc]
  | some b =>
    change after (cfg p (8*j+4) (true::false::true::false::spell (u++Siren.active p j b))) 4=_
    rw [quartet,z,y,g]
    simp [block,Siren.write]

end Rule30.Copper.Prism
