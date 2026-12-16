import Rule30.FlareForestTime
import Rule30.FlareDockUnique

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

open Mill (point base)
open Mill.Socket (bare)

/-- Width and pin addresses depend on the program and width alone.
Every input symbol is copied once, including the inactive phases. -/
def last (p : Program) (n : Nat) := point (allot p n)
def endAt (p : Program) (n : Nat) := last p n+20+↑n+↑(n+2:Nat)
def control (i : Nat) := point i+107
def pin (p : Program) (n i : Nat) : Int :=
  if lasting p n (phase p i) then control i else last p n+20+↑i
def digit (w : Word) (i : Nat) := (w[i]?).getD false
def wires (p : Program) (w : Word) (a : Int) :=
  (List.range w.length).any fun i => digit w i && decide (a=pin p w.length i)

def stamp (n d : Nat) := decide (d%2=1) ^^ decide (d=n+2)

def field (p : Program) (n : Nat) : Row := fun a =>
  if a<last p n+20 then Intercept.board (allot p n) true a
  else if a<last p n+20+↑n then false
  else if endAt p n<a then false
  else if a=endAt p n then true else stamp n (endAt p n-a).toNat
def row (p : Program) (w : Word) : Row := fun a => field p w.length a || wires p w a

variable {p : Program} {w : Word} {a : Int} {n i j : Nat}

theorem asking : wires p w a=true ↔ ∃ i<w.length, digit w i=true ∧ a=pin p w.length i := by
  simp [wires,List.any_eq_true]

theorem west (p : Program) (h : i<n) : control i+3<last p n := by
  have := enough p n
  unfold last control point base;omega

theorem between (p : Program) (h : i<n) :
    21≤pin p n i ∧ pin p n i<endAt p n := by
  have z := west p h
  unfold pin endAt
  split <;> unfold last control point base at * <;> omega

theorem apart (p : Program) (h : i<n) (g : j<n)
    (e : pin p n i=pin p n j) : i=j := by
  have x := west p h
  have y := west p g
  unfold pin at e
  split at e <;> split at e <;> unfold control point base at * <;> omega

theorem fieldLow (p : Program) (h : i<n) : field p n (pin p n i)=false := by
  have e := west p h
  rw [field,pin]
  split
  · rw [if_pos (by omega),Intercept.board,if_neg (by unfold last at e;omega),Mill.Socket.bare,
      same (j:=23) (by unfold control point base;omega)];decide
  rw [if_neg (by omega),if_pos (by omega)]

theorem literal (p : Program) (h : i<w.length) :
    row p w (pin p w.length i)=digit w i := by
  rw [row,fieldLow p h,Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [asking]
  constructor
  · rintro ⟨j,g,d,e⟩
    rw [apart p h g e];exact d
  exact fun r => ⟨i,h,r,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
