import Rule30.QueueVetoFrontClock

/-! Only the width, initial tape age and the location of a
dyadic tap enter this calculation. Both possible second
generation ages are covered in the same installation. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

def power (n : Nat) := 2^command n
def links (n : Nat) := 18*power n
def origin (n : Nat) : Int := 41*↑(links n)+31

theorem twice (n : Nat) : half n=2*power n := Nat.pow_succ' ..
theorem smallReady (n : Nat) : ready n<power n := by
  have g := (geometry n).1
  exact Nat.lt_of_le_of_lt (show ready n≤command n by unfold ready;omega)
    (Nat.lt_two_pow_self)

variable (w : Word) (b : Bool)

def entry := age 0 (data w b)
def beginAt := 7*power w.length-entry w b-ready w.length
def base := beginAt w b+ready w.length
def delay := reach (pin w b)
def date := base w b+4*half w.length+delay w b
def due := date w b+(72+129*links w.length)

theorem initialCost : 0<entry w b ∧ entry w b≤5*power w.length := by
  have h := (Queue.Binary.bounds (data w b)).2
  rw [size,Nat.pow_succ] at h
  have a : 2^length w.length≤power w.length := by
    have g := geometry w.length
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [entry,age,Nat.pow_zero,Nat.one_mul]
  omega

theorem startCost : entry w b+base w b=7*power w.length := by
  have := initialCost w b
  have := smallReady w.length
  unfold base beginAt
  omega

theorem before : date w b<links w.length := by
  have := startCost w b
  have u := bounded w b
  rw [twice] at u
  rw [date,twice,links]
  unfold delay
  omega

theorem ordered : base w b<date w b ∧ date w b<due w b := by
  have := (bounded w b).1
  unfold due date delay
  omega

def time := elapsed program (data w b)
def activation := time w b (command w.length)

theorem activationAge : entry w b+activation w b=age (command w.length) (Parity.result (bit w b)) := by
  let c : Clock := { ref w b with E:=entry w b }
  have h := (Queue.Binary.reaches (c:=c) (p:=program) (w:=data w b)
    (k:=command w.length) rfl (fun i l => alive w b i (by omega))).2.1
  change entry w b+activation w b=age (command w.length) (current w b (command w.length)).tape at h
  rw [completed] at h
  exact h

theorem alternatives : activation w b=base w b+(if bit w b then 3*half w.length else 0) := by
  have p := activationAge w b
  have q := startCost w b
  have l : 2*body (Parity.result (bit w b))+5=(if bit w b then 13 else 7) := by
    cases bit w b <;> rfl
  rw [age,l,←power] at p
  rw [twice]
  cases g : bit w b <;> simp [g] at p ⊢ <;> omega

theorem earlier : activation w b<date w b := by
  have := (bounded w b).1
  rw [alternatives,date,delay]
  split <;> omega

theorem drained (h : bit w b=false) : time w b (command w.length+1)<date w b := by
  have z : (current w b (command w.length+1)).tape=[] := drain w b h
  change age _ (current w b (command w.length+1)).tape-entry w b<_
  rw [z,age,Nat.pow_succ',←power,show body []=0 from rfl,date,twice]
  have := startCost w b
  have := (initialCost w b).1
  omega

end Rule30.QueueVeto.Frontier
