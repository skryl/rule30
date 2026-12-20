import Rule30.TrackSpoolSpindleWatchFourExit

/-!
A Watch contact starts any finite sequence of two-bit updates.
Every intermediate pair is present at its own return site. A
chosen Boolean function of the final pair is the next literal X.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open StripPlan (Part)
open Rule30.Forward (Gate)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500

def evaluate (q : State) (fs : List Op) := fs.foldl (fun v f => f v) q
def program (fs : List Op) (f : Gate) := adapter::(fs.flatMap compile++[outlet f])
def delay (fs : List Op) := 12+42*fs.length+15
def distance (fs : List Op) := 18+69*fs.length+22
def solution (a b : Bool) (fs : List Op) (f : Gate) := answer f (evaluate (state a b) fs)

variable {x : Row} {j : Int} {a b : Bool} {k : Nat} {q : State}
    {fs : List Op} {ps : List Part} {f : Gate}

theorem extent (fs : List Op) : StripPlan.width (fs.flatMap compile)=69*fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons,StripPlan.width_append,ih,size,List.length_cons]
    omega

theorem length (fs : List Op) (f : Gate) : StripPlan.width (program fs f)=distance fs := by
  rw [program,StripPlan.width,StripPlan.width_append,extent]
  change 18+(69*fs.length+22)=_
  unfold distance
  omega

theorem series (h : Port x j q) (s : StripPlan.Ready x j (fs.flatMap compile++ps)) :
    let y := frame x (42*fs.length)
    let r := j-↑(69*fs.length:Nat)
    Port y r (evaluate q fs) ∧ StripPlan.Ready y r ps := by
  induction fs generalizing x j q with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append] at s
    simp only [List.length_nil,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,Ruler.origin]
    exact ⟨h,s⟩
  | cons g fs ih =>
    rw [List.flatMap_cons,List.append_assoc] at s
    obtain ⟨u,v⟩ := transform h s
    have r := ih u v
    dsimp only at r ⊢
    rw [List.length_cons,show 42*(fs.length+1)=42+42*fs.length by omega,
      Ruler.add,show j-↑(69*(fs.length+1):Nat)=j-69-↑(69*fs.length:Nat) by omega]
    exact r

theorem visit (h : Port x j q) (s : StripPlan.Ready x j (fs.flatMap compile++ps))
    (i : Nat) (l : i≤fs.length) :
    Port (frame x (42*i)) (j-↑(69*i:Nat)) (evaluate q (fs.take i)) := by
  rw [←List.take_append_drop i fs,List.flatMap_append,List.append_assoc] at s
  have u := (series (fs:=fs.take i) h s).1
  rw [List.length_take,Nat.min_eq_left l] at u
  exact u

theorem transfer (h : Pair x j a b) (s : StripPlan.Ready x j (program fs f++ps)) :
    let y := frame x (delay fs)
    let r := j-↑(distance fs)
    X y r (solution a b fs f) ∧ StripPlan.Ready y r ps := by
  rw [program,List.cons_append,List.append_assoc,List.singleton_append] at s
  obtain ⟨u,v⟩ := receive h s
  obtain ⟨z,w⟩ := series u v
  have m := send z w
  dsimp only
  rw [delay,show frame x (12+42*fs.length+15)=frame (frame (frame x 12) (42*fs.length)) 15 by
    rw [←Ruler.add,←Ruler.add,Nat.add_assoc],show j-↑(distance fs)=j-18-↑(69*fs.length:Nat)-22 by
      unfold distance;omega]
  exact m

theorem process (h : Ready x j a b k)
    (s : Stock x (j-34) (prepare a k (StripPlan.bits (program fs f++ps)))
      (StripPlan.width (program fs f++ps))) :
    let y := frame x (time (k+1)+delay fs)
    let r := j-34-↑(distance fs)
    X y r (solution (turn a k) b fs f) ∧ StripPlan.Ready y r ps := by
  rw [Ruler.add]
  exact transfer h.pair (h.restored s)

end Rule30.TrackSpool.Spindle.Watch.Four
