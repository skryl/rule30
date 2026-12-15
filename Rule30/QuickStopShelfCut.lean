import Rule30.QuickStopShelfOutcome

/-! Each marked singleton has an active one-cell intervention
that restores the waiting rhythm permanently. Initial symbols
can also be changed independently with the tail held fixed. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Port.Queue (Denied denied Stable)
open Flare.Copy (flip)

set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

def first (w : Word) : Tape := ⟨⟨true,false,false⟩,w⟩
def second (b : Bool) (w : Word) : Tape := ⟨⟨false,true,b⟩,w⟩
def third (w : Word) : Tape := ⟨⟨false,false,true⟩,w⟩

variable (w : Word)

theorem first_denied : Denied (start (first w)) 0 86 := by
  refine denied (k:=0) (n:=39) (r:=22) (ready _) (east _ (by decide))
    (fun j h => False.elim (Nat.not_lt_zero _ h)) (by decide) (by decide) ?_
  change Port.Queue.Safe (Port.Queue.revised (load ⟨true,false,false⟩) _ _ _) 39 22
  decide +kernel

theorem second_denied (b : Bool) : Denied (start (second b w)) 9 92 := by
  have l : 1<count (second b w) := by have := bounds (second b w);omega
  cases b
  · refine denied (k:=1) (n:=45) (r:=14) (ready _) (east _ (by decide))
      (fun j h => (positive _ rfl).1.2 j (Nat.lt_trans h l)) (by decide) (by decide) ?_
    change Port.Queue.Safe (Port.Queue.revised (load ⟨false,true,false⟩) _ _ _) 45 14
    decide +kernel
  refine denied (k:=1) (n:=26) (r:=18) (ready _) (east _ (by decide))
    (fun j h => (positive _ rfl).1.2 j (Nat.lt_trans h l)) (by decide) (by decide) ?_
  change Port.Queue.Safe (Port.Queue.revised (load ⟨false,true,true⟩) _ _ _) 26 18
  decide +kernel

theorem third_denied : Denied (start (third w)) 45 125 := by
  have l : 5<count (third w) := by have := bounds (third w);omega
  refine denied (k:=5) (n:=52) (r:=18) (ready _) (east _ (by decide))
    (fun j h => (positive _ rfl).1.2 j (Nat.lt_trans h l)) (by decide) (by decide) ?_
  change Port.Queue.Safe (Port.Queue.revised (load ⟨false,false,true⟩) _ _ _) 52 18
  decide +kernel

private theorem toggle (a b : Head) (i : Nat) (l : i<4095)
    (e : load b=load a ^^^ 2^i) :
    flip (start ⟨a,w⟩) (1+↑i)=start ⟨b,w⟩ := by
  funext j
  by_cases z : j<4096
  · rw [Flare.Copy.flip,same _ z,same _ z]
    by_cases h : j≤0
    · obtain ⟨u,rfl⟩ : ∃ u : Nat,j= -↑u := ⟨(-j).toNat,by omega⟩
      rw [if_neg (by omega),(initTemplate _).1,(initTemplate _).1]
    obtain ⟨u,rfl⟩ : ∃ u : Nat,j=1+↑u := ⟨(j-1).toNat,by omega⟩
    dsimp only
    rw [template,template,seedRow,seedRow,Decade.east,Decade.east,e,
      Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases g : i=u
    · subst i
      rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false g,Bool.xor_false]
  rw [Flare.Copy.flip,if_neg (by omega),start,start,if_neg z,if_neg z];rfl

theorem independent (a b c : Bool) :
    flip (start ⟨⟨a,b,c⟩,w⟩) 87=start ⟨⟨!a,b,c⟩,w⟩ ∧
    flip (start ⟨⟨a,b,c⟩,w⟩) 84=start ⟨⟨a,!b,c⟩,w⟩ ∧
    flip (start ⟨⟨a,b,c⟩,w⟩) 81=start ⟨⟨a,b,!c⟩,w⟩ := by
  refine ⟨toggle w _ _ 86 (by decide) ?_,toggle w _ _ 83 (by decide) ?_,
    toggle w _ _ 80 (by decide) ?_⟩
  all_goals cases a <;> cases b <;> cases c <;> decide

theorem takeOver (b c : Bool) :
    let x := flip (start ⟨⟨true,b,c⟩,w⟩) 87
    (∀ t,alarm.fires (run x t) ↔ (b || c)=true ∧ t=(if b then (if c then 384 else 450) else 813)) ∧
    (¬recovers x ↔ (b || c)=true) := by
  rw [(independent w true b c).1]
  dsimp only
  constructor
  · intro t
    rw [exact]
    cases b <;> cases c <;> simp [hot,date,count,index]
  rw [live]
  rfl

end Rule30.Quick.Stop.Free.Port.Shelf
