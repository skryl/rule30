import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverLiteral

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All finite binary programs act on the five states. One raw input site per program bit suffices in the initial row, with no changes at neighboring cells. Padding is determined entirely by the number of remaining switches.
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

def span : Nat → Nat
  | 0 => 0
  | k+1 => cells (span k)+span k

def cost : Nat → Nat
  | 0 => 0
  | k+1 => delay (span k)+cost k

def result : List Bool → Map
  | [],j => j
  | b::w,j => result w (update b j)

def stock : List Bool → Tape → Tape
  | [],s => s
  | b::w,s => packet (span w.length) b (stock w s)

theorem execute (w : List Bool) (hn : 2≤n) (h : LiveState x n j)
    (d : drop x n=stock w s) :
    LiveState (steps x (cost w.length)) (n+span w.length) (result w j) ∧
    drop (steps x (cost w.length)) (n+span w.length)=s := by
  induction w generalizing x n j with
  | nil => exact ⟨h,d⟩
  | cons a w ih =>
    rw [stock] at d
    obtain ⟨r,e⟩ := deliver _ hn h d
    rw [List.length_cons,cost,steps_add,span,←Nat.add_assoc,result]
    exact ih (by omega) r e

def blank : Tape := fun _ => false
def tape : List Bool → Tape
  | [] => blank
  | b::w => Rec.concat (packet (span w.length) b blank) (cells (span w.length)) (tape w)

theorem accurate (w : List Bool) (s : Tape) :
    ∀i<span w.length,tape w i=stock w s i := by
  induction w with
  | nil => simp [span]
  | cons a w ih =>
    intro i l
    rw [List.length_cons,span] at l
    rw [tape,stock]
    by_cases e : i<cells (span w.length)
    · rw [Rec.concat,if_pos e]
      exact fixed _ _ _ _ _ e
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : cells (span w.length)≤i)
    change drop (Rec.concat _ _ _) _ r=drop (packet _ _ _) _ r
    rw [Rec.tail,literal _ _ _ r (by omega)]
    exact ih _ (by omega)

def pins : Nat → List Nat
  | 0 => []
  | k+1 => 0::(pins k).map (fun i => cells (span k)+i)

theorem arrived (w : List Bool) : (pins w.length).map (tape w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have q : tape (a::w) 0=a := by
      rw [tape,Rec.concat,if_pos (by unfold cells;omega),pin,if_pos rfl]
    have d : (fun i => tape (a::w) (cells (span w.length)+i))=tape w := Rec.tail _ _ _
    rw [List.length_cons,pins,List.map_cons,q,List.map_map]
    exact congrArg (List.cons a) ((congrArg (List.map · (pins w.length)) d).trans ih)

theorem separation (w v : List Bool) (l : w.length=v.length) (i : Nat)
    (e : i ∉ pins w.length) : tape w i=tape v i := by
  induction w generalizing v i with
  | nil => cases v with
    | nil => rfl
    | cons _ _ => simp at l
  | cons a w ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at l
      rw [List.length_cons,pins,List.mem_cons,List.mem_map,not_or] at e
      rw [tape,tape,←l,Rec.concat,Rec.concat]
      split
      · rw [pin _ a blank,pin _ b blank,if_neg e.1,if_neg e.1]
      · rename_i h
        exact ih v l _ (fun j => e.2 ⟨_,j,by omega⟩)

theorem finite (w : List Bool) : drop (tape w) (span w.length)=blank := by
  induction w with
  | nil => funext i; simp [drop,span,tape]
  | cons a w ih =>
    rw [tape,List.length_cons,span,Rec.split,Rec.tail,ih]

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
