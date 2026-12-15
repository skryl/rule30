import Rule30.CompassBellCrestClimbRank

/-!
The prefix-rank transformation is independent of later slots.
In the initial tape a high contributes its projected charge.
Once aligned, each high contributes its own signed charge.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path

def Valid (d : Phase → Int) (f : Int → Int) : Int → List Phase → Prop
  | _,[] => True
  | r,q::qs => f (r+d q)=f r+amount q ∧ Valid d f (r+d q) qs

theorem raw (r : Int) (qs : List Phase) : Valid amount id r qs := by
  induction qs generalizing r with
  | nil => exact trivial
  | cons q qs ih => exact ⟨rfl,ih _⟩

private theorem count (q : Phase) (h : q.val%7=0) (x : Letter) :
    amount (atOne q x)=(5*weight x+↑(q.val/7))/2 := by
  rcases x with _|(_|_) <;> revert h q <;> decide +kernel

theorem calibrated (s : Phase) (h : s.val%7=0) (r : Int) (x : Letter) :
    scale s (r+weight x)=scale s r+amount (atOne (lane s r) x) := by
  have g : (lane s r).val%7=0 := by
    change (s.val+7*(r%2).toNat)%14%7=0
    omega
  rw [count _ g,scale,scale]
  have e : (lane s r).val=(s.val+7*(r%2).toNat)%14 := rfl
  have b : s.val<14 := s.isLt
  omega

theorem aligned (s : Phase) (h : s.val%7=0) (r : Int) (u : Tape) :
    Valid (tone s) (scale s) r (hits (lane s r) u) := by
  induction u generalizing r with
  | nil => exact trivial
  | cons x u ih =>
    have b := weighted (lane s r) x
    rw [relative] at b
    rw [hits,Valid,b.1,b.2,laneAdd]
    exact ⟨calibrated s h r x,ih _⟩

theorem valid (s : Phase) (h : s.val%7=0) (u : Tape) :
    Valid (tone s) (scale s) 0 (hits s u) := by
  have e := aligned s h 0 u
  rwa [laneZero] at e

theorem sums {d : Phase → Int} {f : Int → Int} {r : Int} {qs : List Phase}
    (g : Valid d f r qs) : f (r+(qs.map d).sum)=f r+(qs.map amount).sum := by
  induction qs generalizing r with
  | nil => simp
  | cons q qs ih =>
    rw [Valid] at g
    rw [List.map_cons,List.sum_cons,←Int.add_assoc,ih g.2,g.1,List.map_cons,
      List.sum_cons,Int.add_assoc]

theorem scaleZero (s : Phase) : scale s 0=0 := by
  have b : s.val<14 := s.isLt
  unfold scale
  omega

theorem aggregate (q : Phase) (h : q.val%7=0) (u : Tape) :
    mass (output q u)=scale q (mass u) := by
  have g := sums (valid q h u)
  rw [Int.zero_add,sumHits,scaleZero,Int.zero_add] at g
  rw [output,total,g]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
