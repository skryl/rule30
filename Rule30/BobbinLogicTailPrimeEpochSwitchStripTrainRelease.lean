import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainBit

/-! At count zero the encoded data reaches the head. Both settings
of the enable bit release the result at the same tick. -/
namespace Rule30.WriteChain.Strip.Head.Train

def shift (e : Bool) := 1+e.toNat

theorem test (n : Nat) (e d : Bool) (v : Word) :
    instruction (line n (register e d++v))=(4,4) ↔ 0<n := by
  cases n with
  | zero =>
    cases e <;> simp [instruction,line,code,Test,pack,atBit,register]
  | succ n => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => rfl⟩

private theorem firstOp (e d : Bool) (v : Word) :
    instruction (register e d++v)=(if e then 2 else 3,1) := by
  cases e <;> rfl

private theorem secondOp (e d : Bool) (v : Word) :
    instruction (tape (register e d++v) 1)=(2,0) := by
  have g := firstOp e d v
  have a : elapsed (register e d++v) 1=(if e then 2 else 3) := by
    rw [elapsed,tape,g,elapsed,Nat.zero_add]
  have b : passed (register e d++v) 1=1 := by rw [passed,tape,g];rfl
  have k : (tape (register e d++v) 1).take 1=[true] := by
    rw [front _ 1 _ _ 1 a b]
    cases e <;> cases d <;> rfl
  generalize tape (register e d++v) 1=w at k ⊢
  cases w with
  | nil => contradiction
  | cons a w =>
    change [a]=[true] at k
    cases k
    rfl

private theorem thirdOp (e d : Bool) (v : Word) :
    instruction (tape (register e d++v) 2)=(if e then (3,1) else (2,0)) := by
  have a : elapsed (register e d++v) 2=(if e then 4 else 5) := by
    rw [elapsed,secondOp,elapsed,tape,firstOp]
    cases e <;> rfl
  have b : passed (register e d++v) 2=1 := by
    rw [passed,secondOp,passed,tape,firstOp];rfl
  have k : (tape (register e d++v) 2).take 3=
      (if e then [false,false,true] else [false,true,d]) := by
    rw [front _ 2 _ _ 3 a b]
    cases e <;> cases d <;> rfl
  generalize tape (register e d++v) 2=w at k ⊢
  cases w with
  | nil => cases e <;> contradiction
  | cons a w =>
    cases w with
    | nil => cases e <;> simp at k
    | cons b w =>
      cases w with
      | nil => cases e <;> simp at k
      | cons c w =>
        cases e <;> simp at k <;> obtain ⟨rfl,rfl,rfl⟩ := k <;> rfl

theorem arrivalTime (e d : Bool) (v : Word) :
    elapsed (register e d++v) 3=7 ∧ passed (register e d++v) 3=shift e := by
  constructor
  · rw [elapsed,thirdOp,elapsed,secondOp,elapsed,tape,firstOp]
    cases e <;> rfl
  rw [passed,thirdOp,passed,secondOp,passed,tape,firstOp]
  cases e <;> rfl

def incoming (e d : Bool) : Word := [true,false,d,!d || e]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem window : ∀e d : Bool,
    allTails 4 (fun v =>
      same (pack (register e d++v)) 7 (2*shift e+2) (incoming e d))=true := by decide +kernel

theorem arrival (e d : Bool) (v : Word) :
    (tape (register e d++v) 3).take 4=incoming e d := by
  obtain ⟨a,b⟩ := arrivalTime e d v
  have k : (pack (register e d++v)).take (2*shift e+2+4+7)=
      (pack (register e d++v.take 4)).take (2*shift e+2+4+7) := by
    cases e <;> simp [pack,register,shift,List.take_take] <;> omega
  rw [front _ 3 _ _ 4 a b,k,forward_take]
  rw [←List.take_drop]
  exact certified (by
    cases e <;> simp [shift,incoming,pack,register] <;> omega) (checked (window e d) v)

end Rule30.WriteChain.Strip.Head.Train
