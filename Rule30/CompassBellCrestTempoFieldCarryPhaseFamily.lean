import Rule30.CompassBellCrestTempoFieldCarryPhaseEncoding

/-! An unbounded number of distinct first source mark dates occurs
at equal input length. The stationary report has one common deadline
for the whole length, including the forever silent miss controls. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def batchInput (n k : Nat) : Word :=
  List.replicate (2*k+1) true++List.replicate (2*(n-k)) false

theorem repeats (n : Nat) (b : Bool) :
    (chunks (List.replicate n b)).length=n*(piece b).length := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih =>
    rw [List.replicate_succ,chunks,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem odd (k : Nat) : parity (List.replicate (2*k+1) true)=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,List.replicate_succ,List.replicate_succ,
      parity,parity,ih]
    rfl

theorem zeros (k : Nat) : parity (List.replicate k false)=false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,parity,ih];rfl

theorem length (n k : Nat) (l : k≤n) : (batchInput n k).length=2*n+1 := by
  rw [batchInput,List.length_append,List.length_replicate,List.length_replicate]
  omega

theorem yes (n k : Nat) : parity (batchInput n k)=true := by
  rw [batchInput,parityAppend,odd,zeros]
  rfl

theorem sourceDate (n k : Nat) (l : k≤n) : probe (batchInput n k)=32*n+23-8*k := by
  rw [probe,command,firstPass,length n k l,batchInput,chunksAppend,List.length_append,
    repeats,repeats,show (piece true).length=4 by rfl,show (piece false).length=8 by rfl]
  omega

theorem distinctDates (n j k : Nat) (l : j<k) (h : k≤n) :
    probe (batchInput n k)<probe (batchInput n j) := by
  rw [sourceDate n k h,sourceDate n j (by omega)]
  omega

theorem family (n k : Nat) (l : k≤n) :
    let w := batchInput n k
    target.marked (go (start w) (32*n+23-8*k)) ∧
    (∀i<32*n+23-8*k,¬target.marked (go (start w) i)) ∧
    Column.Heartbeat.breaks (seed w) (314+30580*((2*n+1)/128+2*n+1+1)) := by
  dsimp only
  rw [←sourceDate n k l,alarm,deadline,dateAt,count,length n k l]
  have g := firstMark _ (yes n k)
  exact ⟨g.1,g.2,(marked _).mpr (yes n k),by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
