import Rule30.CopperAtlasResult
import Rule30.CompassSirenGrow
import Rule30.CopperGuardForkEncoding

/-! An eight-command recoding of the original Siren compiler. Its exclusive alarm contact is low for an actual marker and high for every ordinary bit. -/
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
/-- Both symbols occupy eight phases. At offset four the flag starts
with a literal 0110, while every ordinary bit reads high there. -/
def letter : Cell → Word
  | none => [false,false,false,true,false,true,true,false]
  | some b => [b,b,true,false,true,false,true,false]

def spell : Tape → Word
  | [] => []
  | a::v => letter a++spell v

theorem join (u v : Tape) : spell (u++v)=spell u++spell v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,spell,spell,ih,List.append_assoc]

theorem size (u : Tape) : (spell u).length=8*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [spell,List.length_append,ih,List.length_cons]
    cases a <;> simp [letter] <;> omega

variable (p : Target)
def span := 8*p.prog.size

def rule (i : Nat) : Word :=
  if i%8=1 then spell (Siren.active p (i/8) true) else
  if i%8=3 then letter none else
  if i%8=5 then letter none else []

def program : Program :=
  ⟨span p,by have := p.prog.positive;unfold span;omega,fun i => rule p i.val⟩

def cfg (k : Nat) (w : Word) : Config (program p) :=
  ⟨⟨k%span p,Nat.mod_lt _ (program p).positive⟩,w⟩

def block (j : Nat) (u : Tape) := cfg p (8*j) (spell u)
def input (w : Word) := spell (plain w)
def current (w : Word) := state (program p) (input w)

theorem step (k : Nat) (b : Bool) (v : Word) :
    CTS.next (cfg p k (b::v))=cfg p (k+1) (v++if b then rule p (k%span p) else []) := by
  cases b <;> simp [cfg,CTS.next,program]

theorem activeRule (j : Nat) : Siren.active p (j%p.prog.size) true=Siren.active p j true := by
  simp [Siren.active,Bell.phase,Nat.mod_mod]

theorem slot (j h : Nat) (l : h<8) :
    rule p ((8*j+h)%span p)=
      if h=1 then spell (Siren.active p j true) else
      if h=3 then letter none else if h=5 then letter none else [] := by
  have f := Nat.mod_lt j p.prog.positive
  have g : (8*j+h)%span p=8*(j%p.prog.size)+h := by
    rw [span,←Nat.mod_add_mod,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt (by omega)]
  rw [g,rule,show (8*(j%p.prog.size)+h)%8=h by omega,
    show (8*(j%p.prog.size)+h)/8=j%p.prog.size by omega,activeRule]

theorem transition (w : Word) (i j : Nat) :
    current p w (i+j)=after (current p w i) j := plus _ i j

end Rule30.Copper.Prism
