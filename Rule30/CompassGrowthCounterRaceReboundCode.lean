import Rule30.CompassGrowthCounterRaceReboundX

/-!
The Y half contains periodic material, three ones, and a
blank tail. All the quotient passes use that one front.
The lower X probe and its guard end before site twelve.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

def origin (x : Nat) : Int := Cancel.Feedback.start 0 (x-1)
@[irreducible] def patch (x y : Nat) :=
  List.ofFn fun i : Fin (head (3*y)+3-origin x).toNat => seed x y (origin x+↑i.val)

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start u := origin (Growth.operands u).1
  data u := patch (Growth.operands u).1 (Growth.operands u).2

variable (x y : Nat)

theorem outside (i : Int) (h : i<origin x) : seed x y i=ether i := by
  have d : i<6 := by unfold origin Cancel.Feedback.start at h;omega
  cases x with
  | zero => rw [empty,upper,if_pos (by unfold head;omega)]
  | succ n =>
    have a : Queue.Flare.Base (run (Cancel.Feedback.feed 0 n) (Cancel.Feedback.finish 0 n))
        6 (Cancel.color 6) := by
      rw [Cancel.Feedback.complete];exact Cancel.Feedback.wall_base _
    have b := Queue.Flare.Back.past a
    rw [seed,if_pos (by omega),left,if_pos d,Nat.add_sub_cancel]
    rw [b i (by unfold origin Cancel.Feedback.start at h
                unfold Cancel.Feedback.finish Cancel.Feedback.visit Cancel.base;omega),ether]
    apply Queue.Flare.same
    unfold Cancel.color Cancel.Feedback.finish Cancel.Feedback.visit Cancel.base
    omega

theorem blank (i : Int) (h : head (3*y)+3≤i) : seed x y i=false := by
  rw [seed,if_neg (by unfold head at h;omega),upper,if_neg (by omega),decide_eq_false (by omega)]

theorem encoded : code.row (Growth.input x y)=seed x y := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  have b : code.start (Growth.input x y)=origin x := by simp only [code,a]
  have c : code.data (Growth.input x y)=patch x y := by simp only [code,a]
  rw [Encoding.row,b,c,show code.left=Stop.exterior by rfl,
    show code.right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ h,ether]
    apply Queue.Flare.same
    unfold origin Cancel.Feedback.start at *
    omega
  dsimp only
  split
  · simp only [patch,a,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin x+↑(i-origin x).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank x y i (by omega)]
  simp [Watched.code,Period.read]

theorem splitAt (x' y' : Nat) (i : Int) :
    (i<12 → code.row (Growth.input x y) i=code.row (Growth.input x y') i) ∧
    (12≤i → code.row (Growth.input x y) i=code.row (Growth.input x' y) i) := by
  rw [encoded,encoded,encoded]
  constructor
  · intro h
    simp [seed,upper,h,show i<head (3*y) by unfold head;omega,show i<head (3*y') by unfold head;omega]
  intro h
  simp [seed,Int.not_lt.mpr h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
