import Rule30.CopperChimeCode

/-! Two neutral loader commands followed by twelve-command slots. Bit zero writes ordinary data. Bits three and seven reproduce a flag. -/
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
def block (j : Nat) := 12*j+2
def command (j : Nat) := 12*j+8
def span := 12*p.prog.size

def rule (i : Nat) : Word :=
  if i%12=2 then spell (Siren.active p (i/12) true) else
  if i%12=5 ∨ i%12=9 then letter none else []

def program : Program :=
  ⟨span p,by have := p.prog.positive;unfold span;omega,fun i => rule p i.val⟩

def cfg (k : Nat) (u : Word) : Config (program p) :=
  ⟨⟨k%span p,Nat.mod_lt _ (program p).positive⟩,u⟩

def packet (j : Nat) (u : Tape) := cfg p (block j) (spell u)
def current := state (program p) (input w)
theorem transition (i j : Nat) :
    current p w (i+j)=after (current p w i) j := plus _ i j

theorem step (k : Nat) (b : Bool) (v : Word) :
    CTS.next (cfg p k (b::v))=cfg p (k+1) (v++if b then rule p (k%span p) else []) := by
  cases b <;> simp [cfg,CTS.next,program]

theorem activeRule (j : Nat) : Siren.active p (j%p.prog.size) true=Siren.active p j true := by
  simp [Siren.active,Bell.phase,Nat.mod_mod]

theorem slot (j h : Nat) (l : h<12) :
    rule p ((12*j+h)%span p)=
      if h=2 then spell (Siren.active p j true) else
      if h=5 ∨ h=9 then letter none else [] := by
  have f := Nat.mod_lt j p.prog.positive
  have g : (12*j+h)%span p=12*(j%p.prog.size)+h := by
    rw [span,←Nat.mod_add_mod,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt (by omega)]
  rw [g,rule,show (12*(j%p.prog.size)+h)%12=h by omega,
    show (12*(j%p.prog.size)+h)/12=j%p.prog.size by omega,activeRule]

theorem start : current p w 2=packet p 0 (plain w) := by
  have e : rule p (0%span p)=[] := slot p 0 0 (by decide)
  change CTS.next (CTS.next (cfg p 0 (true::false::spell (plain w))))=_
  rw [step,e];simp only [if_true,List.append_nil,step,if_false,Bool.false_eq_true]
  rfl

theorem six (k : Nat) (a b c d e f : Bool) (v : Word) :
    after (cfg p k (a::b::c::d::e::f::v)) 6=
      cfg p (k+6)
        ((((((v++(if a then rule p (k%span p) else []))++
             (if b then rule p ((k+1)%span p) else []))++
             (if c then rule p ((k+2)%span p) else []))++
             (if d then rule p ((k+3)%span p) else []))++
             (if e then rule p ((k+4)%span p) else []))++
             (if f then rule p ((k+5)%span p) else [])) := by
  change CTS.next (CTS.next (CTS.next (CTS.next (CTS.next (CTS.next (cfg p k _))))))=_
  simp only [step,List.cons_append]

theorem image (i : Nat) (b : Bool) : ∃u, (if b then rule p i else [])=spell u := by
  cases b with
  | false => exact ⟨[],rfl⟩
  | true =>
    rw [if_pos rfl,rule]
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨[none],(List.append_nil _).symm⟩
    exact ⟨[],rfl⟩

end Rule30.Copper.Chime
