import Rule30.CompassSirenGrow

/-! Equal-length Siren inputs b1 followed by 4p ordinary zeros. The first bit is the only input difference. The marked one comes from the first ordinary emission. The other branch keeps emitting ordinary words forever. -/
namespace Rule30.CyclicScan.HornSiren
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

def original : Plan.Target where
  prog := ⟨4,by decide,fun i => [[true],[false,true],[],[false,true]][i.val]!⟩
  mark := 2
  width := 2
  expands := by decide
  fits := by decide

def compiled := target original
def input (p : Nat) (b : Bool) : Word := b::true::List.replicate (4*p) false
def orbit (p : Nat) (b : Bool) (k : Nat) := after (start original (input p b)) k
def date (p : Nat) := 4*p+2

abbrev lo : Cell := some false
abbrev hi : Cell := some true

def pending (b : Bool) : Tape := if b then [hi] else []
def older (n : Nat) : Tape := List.replicate n lo

def live : Nat → Tape
  | 0 => [hi,lo,hi]
  | 1 => [lo,hi,none]
  | 2 => [hi,none]
  | 3 => [none,hi]
  | 4 => [hi,none,none]
  | k+5 => train (k+3)

def rest (b : Bool) (k : Nat) : Tape :=
  if b then live k else if k%2=0 then [lo,hi] else [hi]

theorem idle (j : Nat) : write original j lo=[] := rfl

theorem mainSlot (j : Nat) (l : j%4=0) : write original j hi=[hi] := by
  have e : Bell.phase original j=⟨0,by decide⟩ := Fin.ext l
  rw [write,active,e]
  rfl

theorem markedSlot (j : Nat) (l : j%4=2) : write original j hi=[none] := by
  have e : Bell.phase original j=⟨2,by decide⟩ := Fin.ext l
  rw [write,active,e]
  rfl

theorem otherSlot (j : Nat) (l : j%2=1) : write original j hi=[lo,hi] := by
  rcases (show j%4=1 ∨ j%4=3 by omega) with h|h
  · have e : Bell.phase original j=⟨1,by decide⟩ := Fin.ext h
    rw [write,active,e]
    rfl
  have e : Bell.phase original j=⟨3,by decide⟩ := Fin.ext h
  rw [write,active,e]
  rfl

theorem liveStep (p k : Nat) :
    ∃a u,live k=a::u ∧ live (k+1)=u++write original (date p+k) a := by
  unfold date
  match k with
  | 0 => exact ⟨hi,[lo,hi],rfl,by rw [markedSlot _ (by omega)];rfl⟩
  | 1 => exact ⟨lo,[hi,none],rfl,rfl⟩
  | 2 => exact ⟨hi,[none],rfl,by rw [mainSlot _ (by omega)];rfl⟩
  | 3 => exact ⟨none,[hi],rfl,rfl⟩
  | 4 => exact ⟨hi,[none,none],rfl,by rw [markedSlot _ (by omega)];rfl⟩
  | k+5 =>
    refine ⟨none,train (k+2),more _,?_⟩
    change train (k+4)=train (k+2)++[none,none]
    rw [rear (k+3),rear (k+2),List.append_assoc]
    rfl

theorem restStep (p : Nat) (b : Bool) (k : Nat) :
    ∃a u,rest b k=a::u ∧ rest b (k+1)=u++write original (date p+k) a := by
  cases b
  · by_cases h : k%2=0
    · exact ⟨lo,[hi],by simp [rest,h],by simp [rest,show (k+1)%2≠0 by omega,idle]⟩
    exact ⟨hi,[],by simp [rest,h],by
      rw [otherSlot _ (by unfold date;omega)]
      simp [rest,show (k+1)%2=0 by omega]⟩
  exact liveStep p k

end Rule30.CyclicScan.HornSiren
