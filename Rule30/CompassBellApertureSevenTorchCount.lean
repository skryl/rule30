import Rule30.CompassBellApertureSevenTorchTransmit

/-!
Autonomous count comparison with a fixed stationary detector.
The input side depends only on the command string. The other side
depends only on its length, the comparison target and two outcomes.
-/
namespace Rule30.Watched.Control.Seven.Edge.Torch
open FeedRail
open Rotor (Loaded cost)

def rest (m : Nat) := 168*(m+1)+3
def blocks (m : Nat) := 170*(m+1)+3
def startTime (m k : Nat) := 70*blocks m-5-84*k
def output (k n : Nat) (p q : Bool) := if k<n then true else if n=k then p else q
def due (m k n : Nat) := if k<n then 70*blocks m-84*n else startTime m k+41

def head : Row := fun i =>
  if 1≤i ∧ i≤38 then (0x77c657c1:Nat).testBit (i-1).toNat else wall 0 i

def front (m : Nat) := shift (15*blocks m) head
def stream (cs : List Bool) := combined (rest cs.length) (false::cs) (front cs.length)
def reader (p q : Bool) := Rotor.reader (Rotor.gate false p q)
def controller (m k : Nat) (p q : Bool) := delayRail (reader p q) 0 (startTime m k)
def initial (cs : List Bool) (k : Nat) (p q : Bool) := paste (controller cs.length k p q) (stream cs)

theorem geometry (cs : List Bool) :
    blocks cs.length=remaining (rest cs.length) (false::cs) ∧
    1≤lower (rest cs.length) (false::cs) := by
  have v := Rotor.timing (false::cs)
  simp only [List.length_cons] at v
  unfold blocks remaining rest lower;simp only [List.length_cons];omega

theorem ready (cs : List Bool) : Loaded (front cs.length) (remaining (rest cs.length) (false::cs)) := by
  rw [←(geometry cs).1]
  refine ⟨0x77c657c1,by unfold Onward;decide +kernel,?_⟩
  intro i l
  rw [front,shiftTrain,shift,shift,row]
  by_cases h : i-↑(15*blocks cs.length:Nat)≤0
  · rw [head,if_neg (by omega),Seven.left _ _ h]
  obtain ⟨j,a⟩ : ∃ j : Nat,i-↑(15*blocks cs.length:Nat)=1+↑j :=
    ⟨(i-↑(15*blocks cs.length:Nat)-1).toNat,by omega⟩
  rw [a,Seven.right,head,if_pos (by omega),show ((1:Int)+↑j-1).toNat=j by omega]

theorem signal (cs : List Bool) :
    Records (rest cs.length) (false::cs) (stream cs) ∧
    (∀ j<cost (false::cs),¬alarm.fires (run (stream cs) j)) ∧
    Loaded (run (stream cs) (cost (false::cs))) (rest cs.length) :=
  transmit (ready cs) (geometry cs).2

theorem space (cs : List Bool) {k : Nat} (u : k≤cs.length+1) :
    cost (false::cs)≤startTime cs.length k ∧
      startTime cs.length k-cost (false::cs)+Octo.delay 1+84*k=
        70*rest cs.length+149+84*Rotor.count cs := by
  have v := Rotor.timing (false::cs)
  rw [show Rotor.count (false::cs)=Rotor.count cs by simp [Rotor.count],List.length_cons] at v
  rw [show Octo.delay 1=154 by decide]
  unfold startTime blocks rest;omega

theorem answer (cs : List Bool) (k : Nat) (p q : Bool) (u : k≤cs.length+1) :
    Result (initial cs k p q) (output k (Rotor.count cs) p q) (due cs.length k (Rotor.count cs)) := by
  obtain ⟨_,e,h⟩ := signal cs
  obtain ⟨a,b⟩ := space cs u
  let d := cost (false::cs)
  let x := startTime cs.length k
  let g := Rotor.gate false p q
  have r : d%7=0 := by have := (Rotor.timing (false::cs)).2;unfold d;omega
  have t := prelude (delayRail (reader p q) 0 (x-d)) (d:=0) (n:=d)
    (stable (ready cs) (geometry cs).2) e
  rw [←Rotor.splitRail r,Nat.add_sub_of_le a] at t
  have w := h.result (by unfold rest;omega) 1 g k (Rotor.count cs) b
  have h0 : Rotor.value 1 g k (Rotor.count cs)=output k (Rotor.count cs) p q := by
    have l : Rotor.tie g 1=p ∧ Rotor.below g=q := by unfold g;cases p <;> cases q <;> decide
    rw [Rotor.value,l.1,l.2];rfl
  have h1 : d+Rotor.wait (rest cs.length) (x-d) k (Rotor.count cs)=due cs.length k (Rotor.count cs) := by
    have v := Rotor.timing (false::cs)
    rw [show Rotor.count (false::cs)=Rotor.count cs by simp [Rotor.count],List.length_cons] at v
    unfold due Rotor.wait d x
    split
    · unfold rest blocks;omega
    omega
  rw [←h0,←h1]
  rw [Result] at w ⊢
  split
  · rename_i f;rw [if_pos f] at w;exact t.completes w
  rename_i f;rw [if_neg f] at w
  exact fun j => w (t.eventual.mp j)

end Rule30.Watched.Control.Seven.Edge.Torch
