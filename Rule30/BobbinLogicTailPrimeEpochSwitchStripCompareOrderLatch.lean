import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLive

/-! A certified finite-prefix evaluator. Whenever the final known
cell is high, one more output cell is determined independently of
the unspecified suffix. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (Agree ray)
open Commands (Op)

def covers (x : Row) (i : Int) : List Bool → Prop
  | [] => True
  | a::w => x i=a ∧ covers x (i+1) w

def sweep (a b : Bool) : List Bool → List Bool
  | [] => if b then [!a] else []
  | c::w => localRule a b c :: sweep b c w

def update (w : List Bool) (u : Op) := sweep u.1 u.2 w

theorem sweep_ok {x : Row} {a b : Bool} {i : Int} {w : List Bool}
    (g : x (i-2)=a) (h : x (i-1)=b) (p : covers x i w) :
    covers (ray x 1) i (sweep a b w) := by
  have r {a b : Bool} {i : Int} (g : x (i-2)=a) (h : x (i-1)=b) :
      ray x 1 i=localRule a b (x i) := by
    rw [Carrier.advance,show ray x 0=x by funext j;simp [ray,Rule30.run],g,h]
  induction w generalizing a b i with
  | nil =>
    cases b
    · exact True.intro
    exact ⟨(r g h).trans (by simp [localRule]),True.intro⟩
  | cons c w ih =>
    rw [sweep,covers,r g h,p.1]
    refine ⟨rfl,ih ?_ ?_ p.2⟩
    · rwa [show i+1-2=i-1 by omega]
    rw [Int.add_sub_cancel]; exact p.1

theorem tick {x : Row} {u : Op} {w : List Bool} (g : head x=u)
    (p : covers x 1 w) : covers (ray x 1) 1 (update w u) := by
  rw [←g]
  exact sweep_ok rfl rfl p

theorem execute {x y : Row} {us : List Op} {w : List Bool}
    (h : Agree 0 x (lay us y)) (g : covers x 1 w) :
    covers (ray x us.length) 1 (us.foldl update w) := by
  induction us generalizing x w with
  | nil => rw [List.length_nil,show ray x 0=x by funext k;simp [ray,Rule30.run]];exact g
  | cons u us ih =>
    change Agree 0 x (Commands.undo u (lay us y)) at h
    rw [List.length_cons,Nat.add_comm,Carrier.add,List.foldl_cons]
    exact ih (firstTick h) (tick (front h) g)

theorem slide {x : Row} {w : List Bool} {i : Int} (h : covers x i w) (j : Int) :
    covers (shift x j) (i-j) w := by
  induction w generalizing i with
  | nil => exact True.intro
  | cons a w ih =>
    rw [covers,shift,show j+(i-j)=i by omega,show i-j+1=i+1-j by omega]
    exact ⟨h.1,ih h.2⟩

theorem drop {x : Row} {w : List Bool} (h : covers x 1 w) :
    covers (shift x 2) 1 (w.drop 2) := by
  cases w with
  | nil => exact True.intro
  | cons a w =>
    cases w with
    | nil => exact True.intro
    | cons b w => exact slide h.2.2 2

theorem beginAt {x : Row} {i : Int} {w : List Bool} (h : covers x i w)
    (n : Nat) : covers x (i+↑n) (w.drop n) := by
  induction n generalizing i w with
  | zero => simpa
  | succ n ih =>
    cases w with
    | nil => exact True.intro
    | cons a w =>
      rw [show i+↑(n+1:Nat)=i+1+↑n by omega]
      exact ih h.2

theorem sub {x : Row} {i : Int} {w : List Bool} (h : covers x i w)
    (n : Nat) : covers x i (w.take n) := by
  induction n generalizing i w with
  | zero => exact True.intro
  | succ n ih =>
    cases w with
    | nil => exact True.intro
    | cons a w => exact ⟨h.1,ih h.2⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
