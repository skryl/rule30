import Rule30.TrackBeaconMarkers

/-! Use command 57 and command 80 of each variable frame in the
first bank. The three possible pairs are 11, 00 and 01. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin
open Residue.Deck (lead)
set_option Elab.async false

def pair : Slot → Word
  | some true => [true,true]
  | some false => [false,false]
  | none => [false,true]

def position : Slot → Nat
  | some true => 7
  | some false => 10
  | none => 4

theorem atPlace (a : Slot) :
    piece a=Weave.input (Track.frame Script.payload (position a) (16*Script.alphabet.B)) := by
  have v (a : Slot) :
      Script.alphabet.place (.cell false (.plain .seek (letter a)))=position a := by
    cases a with
    | none => rfl
    | some b => cases b <;> rfl
  have g (k : Nat) : Track.width Script.machine k
      (.cell false (.plain .seek (letter a)))=16*k := by
    cases a with
    | none => rfl
    | some b => cases b <;> rfl
  rw [piece,Residue.Deck.cell,Residue.Deck.wrap,Track.Alphabet.block,v,g]

def wires (w : Word) := [w[57]?.getD false,w[80]?.getD false]

theorem sampled (a : Slot) (v : Word) : wires (piece a++v)=pair a := by
  obtain ⟨u,e⟩ := initial
  rw [atPlace,e]
  generalize 16*Script.alphabet.B=k
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

def takePairs (K : Nat) : Nat → Word → Word
  | 0,_ => []
  | n+1,w => wires w++takePairs K n (w.drop K)

def payload (u : Slots) := u.flatMap pair

theorem read (u : Slots) (v : Word) :
    takePairs width u.length (field u++v)=payload u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have z : (piece a++(field u++v)).drop width=field u++v := by
      rw [←widthOf a,List.drop_left]
    rw [List.length_cons,field,List.flatMap_cons,←field,List.append_assoc,takePairs,
      sampled,z,ih]
    rfl

variable {m : Nat} (p : Script.Table m) (i : Fin m)

def select (w : Word) := takePairs width (number p i w.length) (w.drop lead.length)

theorem project (u : Slots) : select p i (raw p i u)=payload u := by
  rw [select,slotsOf,format]
  simp only [List.append_assoc,List.drop_left]
  exact read _ _

theorem canonical (x y : Nat) :
    select p i (Script.input p ⟨i,x,y⟩)=payload (sorted x y) := by
  rw [←normal,project]

end Rule30.TrackBeacon.Shuffle
