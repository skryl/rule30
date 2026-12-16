import Rule30.CopperPrismCycle

/-! Mirror the entire Siren execution on the eight-command stream. The unmarked empty configuration is explicitly covered. A flag cannot occur unless the supplied target really read a marked one. -/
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
def pop (p : Target) (j : Nat) : Tape → Tape
  | [] => []
  | a::u => u++Siren.write p j a

variable (p : Target) (w : Word)
def stream : Nat → Tape
  | 0 => plain w
  | j+1 => pop p j (stream j)

def original (j : Nat) := after (Siren.start p w) (4*j)
def row (j : Nat) := current p w (8*j)
def Mark (j : Nat) := ∃v, stream p w j=none::v
def Yes := Halts CTS.next p.marked (CTS.initial p.prog w)

theorem link (j : Nat) :
    ((stream p w j=[] ∧ halted (original p w j) ∧ halted (row p w j)) ∨
     (original p w j=Siren.packet p j (stream p w j) ∧ row p w j=block p j (stream p w j))) := by
  induction j with
  | zero => exact .inr ⟨Siren.source p w,rfl⟩
  | succ j ih =>
    have z : original p w (j+1)=after (original p w j) 4 := by
      rw [original,Nat.mul_succ,add];rfl
    have y : row p w (j+1)=after (row p w j) 8 := by
      rw [row,Nat.mul_succ,transition];rfl
    rw [y,z,stream]
    rcases ih with ⟨e,a,b⟩|⟨a,b⟩
    · rw [e,pop,Siren.freeze a,Siren.freeze b];exact .inl ⟨rfl,a,b⟩
    rw [a,b]
    cases stream p w j with
    | nil => exact .inl ⟨rfl,rfl,rfl⟩
    | cons d v =>
      rw [Siren.cycle,cycle,pop]
      exact .inr ⟨rfl,rfl⟩

theorem tracks (j : Nat) :
    (original p w j).tape=Siren.render (stream p w j) ∧
      (row p w j).tape=spell (stream p w j) := by
  rcases link p w j with ⟨e,a,b⟩|⟨a,b⟩
  · rw [e];exact ⟨a,b⟩
  rw [a,b];exact ⟨rfl,rfl⟩

theorem packetAt {j : Nat} {a : Cell} {u : Tape} (h : stream p w j=a::u) :
    row p w j=block p j (a::u) := by
  rcases link p w j with ⟨e,_⟩|⟨_,z⟩
  · rw [h] at e;contradiction
  rw [z,h]

theorem reserved (j : Nat) : none∈stream p w j ↔
    ∃i, 4*i<4*j ∧ p.marked (after (CTS.initial p.prog w) i) := by
  rw [←Siren.occurs,←(tracks p w j).1,←Siren.test]
  exact Siren.onset p w _

theorem honest {j : Nat} (e : Mark p w j) : Yes p w := by
  obtain ⟨u,h⟩ := e
  obtain ⟨i,_,z⟩ := (reserved p w j).mp (by rw [h];simp)
  exact ⟨i,z⟩

theorem persistent (j : Nat) (h : none∈stream p w j) (d : Nat) :
    none∈stream p w (j+d) := by
  obtain ⟨i,l,z⟩ := (reserved p w j).mp h
  exact (reserved p w (j+d)).mpr ⟨i,by omega,z⟩

end Rule30.Copper.Prism
