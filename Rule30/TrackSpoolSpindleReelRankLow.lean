import Rule30.TrackSpoolSpindleReelRankSchedule

/-!
The same lane runs any prescribed number of low turns. In every
turn the generated Y tag and the generated X tag carry their own
presence information. Addresses use the frame template and ordinal
only, including for lanes whose long appendant is absent.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Pass (printed select retained)
open Burst (Symbol took)
set_option maxHeartbeats 4200000

def operation (k : Nat) (t : Tag) : Op :=
  (if regular k t.rank then t.cmd else none,regular (k+1) t.rank)
def batch (P g : Word) (n i k : Nat) := (tickets P g n i).map (operation k)
def low (P g : Word) (n i : Nat) : Nat → List Op
  | 0 => []
  | k+1 => low P g n i k++batch P g n i k
def chain (P g : Word) (n t : Nat) (tail : Plan) : Plan where
  width := (P.length+2)*t+tail.width
  ops := fun i => low P g n i t++tail.ops i
  size := by
    intro i
    rw [List.length_append,tail.size]
    suffices e : (low P g n i t).length=(P.length+2)*t by rw [e]
    induction t with
    | zero => simp [low]
    | succ k ih =>
      rw [low,List.length_append,ih,batch,List.length_map,tickets_length,Nat.mul_succ]

def date (P : Word) (n k : Nat) :=
  advance n (P.length+1)+Reel.date ((P.length+2)*k)
def start (P : Word) (n m k i : Nat) :=
  line (Reel.start (atLane P n m i) n (P.length+1)) ((P.length+2)*k)

def lowY (P : Word) (x : Row) (n m k i : Nat) :=
  ys (frame x (date P n k)) (start P n m k i) (P.length+2)
def lowX (P : Word) (x : Row) (n m k i : Nat) :=
  zs (frame x (date P n k)) (start P n m k i) (P.length+2)

theorem size (P g : Word) (n i k : Nat) : (low P g n i k).length=(P.length+2)*k := by
  induction k with
  | zero => simp [low]
  | succ t ih =>
    rw [low,List.length_append,ih,batch,List.length_map,tickets_length,Nat.mul_succ]

theorem action (k : Nat) (t : Tag) (a : Symbol) :
    y a (operation k t)=showTag (regular k) output a t ∧
    z a (operation k t)=showTag (regular (k+1)) input a t := by
  by_cases h : 2^(k+1)∣t.rank
  · have q := Nat.dvd_trans (by rw [Nat.pow_succ];exact Nat.dvd_mul_right .. : 2^k∣2^(k+1)) h
    simp [y,z,operation,regular,showTag,h,q,Burst.accept]
  by_cases q : 2^k∣t.rank <;> simp [y,z,operation,regular,showTag,h,q,Burst.accept,claim,printed]

variable {P g w : Word} {x : Row} {n i k t : Nat} {b : Bool}
  {tail : Plan} {ns : List Nat}

theorem splitLow (P g : Word) (n i : Nat) (l : k<t) :
    ∃v,low P g n i t=low P g n i k++batch P g n i k++v := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [low]
    by_cases e : k=t
    · subst t;exact ⟨[],by rw [List.append_nil]⟩
    obtain ⟨v,h⟩ := ih (by omega)
    exact ⟨v++batch P g n i t,by rw [h,List.append_assoc]⟩

theorem release {v : List Op} {m : Nat}
    (h : Lane x (atLane P n m i) P i 0 n b (low P g n i k++v)) :
    Loaded (frame x (date P n k)) (start P n m k i) (select i n b) v := by
  have e := h.after.run.2.2
  rw [size,←Ruler.add] at e
  exact e

theorem spot (h : Bank x P n (chain P g n t tail) w) (l : k<t) (u : w[i]?=some b) :
    let m := (chain P g n t tail).width
    lowY P x n m k i=(tickets P g n i).flatMap (showTag (regular k) output (select i n b)) ∧
    lowX P x n m k i=(tickets P g n i).flatMap (showTag (regular (k+1)) input (select i n b)) := by
  let m := (chain P g n t tail).width
  obtain ⟨v,r⟩ := splitLow P g n i l
  have s : Lane x (atLane P n m i) P i 0 n b (low P g n i t++tail.ops i) := h.get u
  rw [r,List.append_assoc,List.append_assoc] at s
  have p := (release s).run
  rw [batch,List.length_map,tickets_length,List.flatMap_map,List.flatMap_map] at p
  dsimp only
  refine ⟨p.1.trans ?_,p.2.1.trans ?_⟩
  · exact congrArg (fun f => (tickets P g n i).flatMap f) (funext fun r => (action k r _).1)
  exact congrArg (fun f => (tickets P g n i).flatMap f) (funext fun r => (action k r _).2)

theorem turn (h : Bank x P n (chain P (guide ns) n t tail) w) (l : k<t)
    (a : Fits ns (took n 0 w)) (d : 2^(k+1)∣P.length) :
    let m := (chain P (guide ns) n t tail).width
    let v := generated P n w
    gather (lowY P x n m k) 0 w.length=(retained k 0 v).flatMap output ∧
    gather (lowX P x n m k) 0 w.length=(retained (k+1) 0 v).flatMap input := by
  have q := Nat.dvd_trans (by rw [Nat.pow_succ];exact Nat.dvd_mul_right .. : 2^k∣2^(k+1)) d
  dsimp only
  rw [←kept,←kept]
  exact ⟨outputAt a (regular_shift q) (fun _ _ u => (spot h l u).1),
    outputAt a (regular_shift d) (fun _ _ u => (spot h l u).2)⟩

end Rule30.TrackSpool.Spindle.Reel.Rank
