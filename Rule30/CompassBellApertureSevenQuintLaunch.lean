import Rule30.CompassBellApertureSevenQuintTable

/-!
Three literal inputs in a finite patch produce eight distinct first
arrival times on the untouched period-15 background.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quint
open FeedRail

def patch (a b z : Bool) : Row := fun i =>
  if i= -168 ∧ z=true then true
  else if i=5 then a else if i=15 then b else
  if 1≤i ∧ i≤22 then (0x353564:Nat).testBit (i-1).toNat else wall 0 i

def flight (N : Nat) (a b z : Bool) := shift (15*N) (patch a b z)
def atA (N : Nat) : Int := 15*N+5
def atB (N : Nat) : Int := 15*N+15
def atZ (N : Nat) : Int := 15*N-168
def site (N : Nat) : Int := 15*N-81

def time (N : Nat) := 18+70*N
def pad (z : Bool) := if z then 22 else 6

def delay (a b z : Bool) : Nat :=
  if z then if a then if b then 756 else 1134 else if b then 434 else 1281
  else if a then if b then 63 else 35 else if b then 56 else 119

def arrival (N : Nat) (a b z : Bool) := delay a b z+70*N

def rounds (a b z : Bool) := arrival (pad z) a b z/7

def exits (a b z : Bool) :=
  journey (rounds a b z) (capture (flight (pad z) a b z) (38+7*rounds a b z))

theorem shiftFlight (N k : Nat) (a b z : Bool) :
    flight (N+k) a b z=shift (15*k) (flight N a b z) := by
  rw [flight,flight,←shifts,←Nat.left_distrib]

theorem ready {N : Nat} {a b z : Bool} (u : pad z≤N) :
    Stable (flight N a b z) := by
  intro i h
  have e : ¬(i-↑(15*N:Nat)= -168 ∧ z=true) := by
    rintro ⟨j,rfl⟩;unfold pad at u;simp at u;omega
  rw [flight,shift,patch,if_neg e,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    wall,wall,show (i-↑(15*N:Nat))%15=i%15 by omega]

theorem times (a b z : Bool) :
    pad z≤22 ∧ 18<delay a b z ∧ 7*rounds a b z=arrival (pad z) a b z := by
  cases a <;> cases b <;> cases z <;> decide

theorem distinct (N : Nat) (a b z u v w : Bool) :
    arrival N a b z=arrival N u v w ↔ a=u ∧ b=v ∧ z=w := by
  rw [arrival,arrival,Nat.add_right_cancel_iff]
  decide +revert +kernel

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private theorem yes00 : exits false false true=true := by decide +kernel
private theorem yes01 : exits false true true=true := by decide +kernel
private theorem yes10 : exits true false true=true := by decide +kernel
private theorem yes11 : exits true true true=true := by decide +kernel
private theorem plain : ∀ a b, exits a b false=true := by decide +kernel

theorem valid (a b z : Bool) : exits a b z=true := by
  cases z
  · exact plain a b
  cases a <;> cases b
  · exact yes00
  · exact yes01
  · exact yes10
  · exact yes11

theorem natural {N : Nat} (a b z : Bool) (h : pad z≤N) :
    First (flight N a b z) (arrival N a b z) := by
  have e := transmit (ready (N:=pad z) (a:=a) (b:=b) (z:=z) (Nat.le_refl _))
    (valid a b z) (N-pad z)
  rw [←shiftFlight,Nat.add_sub_of_le h,(times a b z).2.2,arrival,
    show delay a b z+70*pad z+70*(N-pad z)=arrival N a b z by unfold arrival;omega] at e
  exact e

end Rule30.Watched.Control.Seven.Edge.Quint
