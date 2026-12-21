import Rule30.BobbinLogicTailPrimeRotorRun
import Rule30.ComplexityThirtyEntrance

/-!
An arbitrary pulse count in front of the rotor. The thirty-state
entrance, a single B tile and an infinite A tail suffice. The first
620 A copies are used to prepare the rotor. This is one fixed
physical supply, independent of the pulse count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 24000

def entrance : Tape := Thirty.entrance (place 1 stock)

def stretch : List Tile := 1 :: List.replicate 620 0

structure Waiting (x : Tape) (n i : Nat) : Prop where
  field : drop x n=stock
  pulses : Distance x n i
  ready : Ready (steps x (12*i)) n

theorem repeat_stock (k : Nat) : tape (List.replicate k 0) stock=stock := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,tape,ih]
    exact Stage.fixed (l:=14) (0x3e28:Nat).testBit 1

theorem repeat_length (k : Nat) : span (List.replicate k 0)=14*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,span,ih,Nat.mul_succ,Nat.add_comm]
    rfl

theorem shifted (k : Nat) : drop stock (14*k)=stock := by
  rw [←repeat_length,←repeat_stock k]
  have u := Prime.tail (List.replicate k 0) stock
  rw [repeat_stock] at u
  rw [repeat_stock]
  exact u

private theorem layout : tape stretch stock=place 1 stock := by
  rw [stretch,tape,repeat_stock]

private theorem size : span stretch=8700 := by
  rw [stretch,span,repeat_length];rfl

private def raw := 0xf8ba8 ||| (bits 620 <<< 20)

private theorem same : Thirty.raw stretch=raw := by decide +kernel

private theorem valid :
    Horizon.check 8700 raw 2100 Thirty.marker 4998 (Thirty.withTail 466 signal)=true := by
  decide +kernel

variable {x : Tape} {n i : Nat}

private theorem charge (f : Horizon.Seen x n 2100 Thirty.marker)
    (d : drop x n=place 1 stock) :
    Distance x (n+8700) 466 ∧ Ready (steps x 5592) (n+8700) := by
  have p : Window x n 8700 raw.testBit := by
    rw [←size,←same]
    intro j hj
    rw [←layout] at d
    exact (congrFun d j).trans (Thirty.pack stretch _ _ hj)
  have k : Horizon.Seen x (n+8700) (5592+1506)
      (Thirty.pulse 466+4^5592*signal) :=
    Horizon.checked (m:=2100) (t:=4998) (u:=Thirty.marker)
      (b:=Thirty.withTail 466 signal) (by decide) p f valid
  obtain ⟨a,b⟩ := Horizon.separate k (Thirty.fits 466)
  have l := (Thirty.seen x (n+8700) 466).mp a
  refine ⟨l,b,l.stock ?_ wind⟩
  rw [Rec.split,d,←layout,←size,Prime.tail]

theorem feed (hn : 2≤n) (h : Running x n i false) (d : drop x n=entrance) :
    Waiting (steps x 17268) (n+27524) i := by
  obtain ⟨p,q⟩ := Thirty.receive hn h d
  rw [Thirty.withTail] at p
  obtain ⟨a,b⟩ := Horizon.separate p (Thirty.fits i)
  have y := (Thirty.seen _ _ i).mp a
  have l : drop (steps (steps x 11676) (12*i)) (n+18824)=place 1 stock := by
    rw [Repeat.before,show trace _ _ _=stack i from y,q,←layout,Weight.waiting,
      stack,Field.cycle wind,layout]
  obtain ⟨m,r⟩ := charge b l
  have e : Distance (steps x 11676) (n+18824+8700) i := by
    rw [←size]
    apply Thirty.through stretch y
    rw [l,layout]
  have g : Distance (steps x 11676) (n+18824+8700) (466+i) := by
    rw [Distance,Nat.add_comm 466 i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from m,
      show trace _ _ _=_ from e,Nat.add_comm i,append_train]
  obtain ⟨z,v⟩ := g.split
  have u := z.stock (s:=stock) (by rw [Rec.split,q,←layout,←size,Prime.tail]) wind
  rw [←steps_add,Nat.add_assoc] at u v
  rw [←steps_add,Nat.add_comm (12*i),steps_add,←steps_add x,Nat.add_assoc n] at r
  exact ⟨u,v,r⟩

end Field.Pair.Prime.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
