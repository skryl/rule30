import Rule30.BobbinLogicReturnPressureShortPair

/-! A low-digit pop can reweight the *same* unbounded population.
Each active residue has a bridge to a single high 2. Three independent
repeat counts then fix the multiplier before returning to 230022. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
open Drift (Sends)
open Action (rep)
open Pressure.Short (unit digit rest active grow)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def twice : Tape := [3,2,2,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,1,2]
def thrice : Tape := [3,2,4,3,4,4,4,1,1,4,4,4,4,4,4,3,2,4,1,0,2,4,2,3,4,4,4,4,4,4,4,3,1,0,4,0,3,3,0]

theorem two : Sends twice [2] twice (rep [2] 2) := by
  apply Reel.sound
  decide +kernel

theorem three : Sends thrice [2] thrice (rep [2] 3) := by
  apply Reel.sound
  decide +kernel

def bridge (b : Bool) : Tape := if b then
  [4,4,4,4,4,4,4,4,4,4,4,4,1,0,4,4,3,3,4] else
  [0,4,4,4,1,3,4,4,4,4,4,4,4,4,3,3,2]

theorem single (b : Bool) : Sends (bridge b) (rest b) (bridge b) [2] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem product {s t : Tape} {a b : Nat} (x : Sends s [2] s (rep [2] a))
    (y : Sends t [2] t (rep [2] b)) :
    Sends (s++t) [2] (s++t) (rep [2] (a*b)) := by
  rw [Nat.mul_comm,rep.mul]
  exact x.thenRun (Scale.copies y a)

theorem iterate {s : Tape} {a : Nat} (x : Sends s [2] s (rep [2] a)) (n : Nat) :
    Sends (rep s n) [2] (rep s n) (rep [2] (a^n)) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rep,Nat.pow_succ,Nat.mul_comm]
    exact product x ih

structure ScaleBy where
  twos : Nat
  threes : Nat
  fives : Nat

def value (d : ScaleBy) := 2^d.twos*3^d.threes*5^d.fives
def clock (d : ScaleBy) := rep twice d.twos ++ rep thrice d.threes ++ shifts d.fives

theorem multiply (d : ScaleBy) : Sends (clock d) [2] (clock d) (rep [2] (value d)) :=
  product (product (iterate two _) (iterate three _)) (scaled _)

private theorem lengthRepeat (p : Tape) (m : Nat) : (rep p m).length=p.length*m := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem span (d : ScaleBy) : (clock d).length=23*d.twos+39*d.threes+37*d.fives := by
  rw [clock,List.length_append,List.length_append,width,lengthRepeat,lengthRepeat]
  rfl

def suffix (d : ScaleBy) (b : Bool) (pad : Nat) :=
  bridge b ++ clock d ++ idle pad ++ grow

theorem weigh (d : ScaleBy) (b : Bool) (pad : Nat) :
    Sends (suffix d b pad) (rest b) (suffix d b pad) (rep unit (value d)) :=
  (((single b).thenRun (multiply d)).thenRun (Scale.copies (fixed pad) _)).thenRun
    (Scale.copies Pressure.Short.transfer _)

theorem pop (d : ScaleBy) (b : Bool) (pad x : Nat) :
    Sends (Pressure.Short.start (some b) ++ suffix d b pad) (rep unit (5*x+digit b))
      (active (some b) ++ suffix d b pad) (rep unit (value d*x)) := by
  have a := (Pressure.Short.head b).thenRun (Sends.empty (suffix d b pad))
  have k := (Pressure.Short.body b).thenRun (weigh d b pad)
  rw [Nat.add_comm,rep.add,rep.mul,rep.mul]
  exact a.join (Scale.copies k x)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
