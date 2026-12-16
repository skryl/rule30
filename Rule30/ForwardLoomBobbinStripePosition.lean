import Rule30.ForwardLoomBobbinStripeTable

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

theorem atStation (j : Nat) : pos j=station j+↑(offset (slot j)) := by
  have h := (geometry (slot j)).1
  have e : (slot j).val=j%5 := rfl
  unfold pos station distance
  omega

theorem separated (i j : Nat) (l : i<j) : pos i+746≤pos j := by unfold pos;omega

theorem furtherWest {x : Row} {b : Int} {t : Nat} (g : Lower x b t) (n : Nat) :
    Lower x (b-41*↑n) (t+n) := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem lowerBase (j k : Nat) : Lower base (station j+533*↑k) (phase (slot j)) := by
  have g := furtherWest (Poll.intact 0 11 (7*(j/5+1)+k)) (91-index (slot j))
  obtain ⟨_,l,_,_,e,_⟩ := geometry (slot j)
  rw [show (0:Int)+533*↑(7*(j/5+1)+k:Nat)-41*↑(91-index (slot j):Nat)=station j+533*↑k
      by unfold station distance;omega] at g
  exact g.phase e

theorem lowerEnd (j : Nat) : Lower base (station j) (phase (slot j)) := by
  simpa using lowerBase j 0

theorem upperBase (j : Nat) : Has base (station j+1) 320 (raw (slot j)) := by
  intro i l
  rw [stock _ ⟨i,l⟩,show station j+1+↑i=station j+533*↑(1:Nat)-↑(532-i:Nat) by omega,
    lowerBase]

theorem virgin (j : Nat) : base (pos j)=false := by
  obtain ⟨_,_,l,r,_,_,e⟩ := geometry (slot j)
  have h := upperBase j (offset (slot j)-1) (by omega)
  rw [e,show station j+1+↑(offset (slot j)-1:Nat)=pos j by rw [atStation];omega] at h
  exact h.symm

def model (j : Nat) := lay (station j) (phase (slot j)) (raised (slot j))
def Event (x : Row) (j : Nat) := ∀i,i≤station j+320 → x i=model j i

theorem modelAt (j : Nat) (i : Int) (l : i≤station j+320) :
    model j i=(base i ^^ decide (i=pos j)) := by
  by_cases a : i≤station j
  · have b := (geometry (slot j)).2.2.1
    have e : i≠pos j := by rw [atStation];omega
    rw [decide_eq_false e,Bool.xor_false]
    obtain ⟨z,rfl⟩ : ∃z : Nat,i=station j-↑z := ⟨(station j-i).toNat,by omega⟩
    rw [model,lower,lowerEnd]
  obtain ⟨z,rfl⟩ : ∃z : Nat,i=station j+1+↑z := ⟨(i-station j-1).toNat,by omega⟩
  have b := (geometry (slot j)).2.2.1
  rw [model,Canal.upper,raised,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
    upperBase _ z (by omega)]
  simp only [show offset (slot j)-1=z ↔ station j+1+↑z=pos j by rw [atStation];omega]

end Rule30.ForwardLoom.Bobbin.Stripe
