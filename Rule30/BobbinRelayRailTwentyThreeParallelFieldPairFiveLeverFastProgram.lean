import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverFast

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The schedule for k independent controls needs exactly
(6960/9)*(10^k-1) ticks. A final unpadded triple can be
executed in 696 more ticks.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

namespace Fast

def span (D : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => size D+span (advance D) k

def cost (D : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ticks D+cost (advance D) k

theorem schedule (D k : Nat) :
    9*cost D k+12*(9*D+580)=12*(9*D+580)*10^k ∧
    span D k ≤ 2*cost D k := by
  induction k generalizing D with
  | zero => simp [cost,span]
  | succ k ih =>
    obtain ⟨e,l⟩ := ih (advance D)
    rw [span,cost,Nat.pow_succ,Nat.mul_comm (10^k),←Nat.mul_assoc,
      show 12*(9*D+580)*10=12*(9*advance D+580) by unfold advance;omega,←e]
    unfold ticks size pads advance at *
    omega

def stock (D : Nat) : List Bool → Tape → Tape
  | [],s => s
  | b::w,s => link D b (stock (advance D) w s)

theorem execute (D : Nat) (w : List Bool) (hn : 2≤n) (h : LiveState x n j)
    (d : drop x n=stock D w s) :
    LiveState (steps x (cost D w.length)) (n+span D w.length) (result w j) ∧
    drop (steps x (cost D w.length)) (n+span D w.length)=s := by
  induction w generalizing D x n j with
  | nil => exact ⟨h,d⟩
  | cons a w ih =>
    rw [stock] at d
    obtain ⟨r,e⟩ := issue _ hn h d
    rw [List.length_cons,cost,steps_add,span,←Nat.add_assoc,result]
    exact ih _ (by omega) r e

def slot (D : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => 0::(slot (advance D) k).map (fun i => size D+i)

theorem inside (D k : Nat) (i : Nat) (h : i ∈ slot D k) : i<span D k := by
  induction k generalizing D i with
  | zero => simp [slot] at h
  | succ k ih =>
    rw [slot,List.mem_cons,List.mem_map] at h
    rw [span]
    rcases h with rfl|⟨i,l,rfl⟩
    · unfold size;omega
    exact Nat.add_lt_add_left (ih _ _ l) _

theorem placed (D : Nat) (w : List Bool) (s : Tape) :
    (slot D w.length).map (reserve D (stock D w s))=w := by
  induction w generalizing D with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,slot,List.map_cons,stock,List.map_map]
    have h := entry D b (pause (pads D) (stock (advance D) w s))
    have e : reserve D (link D b (stock (advance D) w s)) 0=b := h
    rw [e]
    apply congrArg (List.cons b)
    exact (congrArg (List.map · (slot (advance D) w.length)) (reset D b _)).trans
      (ih (advance D))

def limit (D : Nat) : Nat → Nat
  | 0 => D
  | k+1 => limit (advance D) k

theorem uniform (D : Nat) (w : List Bool) (s : Tape) :
    drop (reserve D (stock D w s)) (span D w.length)=reserve (limit D w.length) s := by
  induction w generalizing D with
  | nil => funext i; simp [stock,span,drop,limit]
  | cons b w ih =>
    rw [List.length_cons,span,Rec.split,stock,reset,ih,limit]

end Fast

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
