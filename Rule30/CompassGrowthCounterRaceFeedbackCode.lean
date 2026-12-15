import Rule30.CompassGrowthCounterRaceFeedbackSim

/-!
For each finite table P, a period-143 exterior on the left and
zeros on the right. No field combines the two input amounts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Stop (detector)

def start (p y : Nat) : Int := 6-143*(64*(↑p+1)+34+3*↑y)

@[irreducible] def patch (p x y : Nat) := List.ofFn fun i : Fin (head (x+1)+3-start p y).toNat =>
  board p x y (start p y+↑i.val)

def code (p : Nat) : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start u := start p (Growth.operands u).2
  data u := patch p (Growth.operands u).1 (Growth.operands u).2

variable (p x y : Nat)

theorem outside (i : Int) (h : i<start p y) : board p x y i=ether i := by
  let d := finish p y-meet p
  have e : meet p+d=finish p y := by unfold d finish visit meet;omega
  have a : Queue.Flare.Base (run (run (feed p y) (meet p)) d) 6 (color 6) := by
    rw [←run_add,e,complete];exact wall_base _
  have f := Queue.Flare.Back.past a
  have g : Queue.Flare.Base (run (field p y) (meet p)) (6-32*↑d) (color 6-71*↑d) := by
    intro j l
    rw [lowerAt _ _ (by omega)]
    exact f j l
  have w := Queue.Flare.Back.past g
  rw [board,if_pos (by unfold start at h;omega),w i (by
    unfold start at h
    unfold finish visit base at e
    omega),ether]
  apply Queue.Flare.same
  unfold finish visit base at e
  unfold color
  omega

theorem blank (i : Int) (h : head (x+1)+3≤i) : board p x y i=false := by
  rw [board,if_neg (by unfold head at h;omega),upper,if_neg (by omega),decide_eq_false (by omega)]

theorem encoded : (code p).row (Growth.input x y)=board p x y := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  have b : (code p).start (Growth.input x y)=start p y := congrArg (fun t : Nat × Nat => start p t.2) a
  have c : (code p).data (Growth.input x y)=patch p x y := congrArg (fun t : Nat × Nat => patch p t.1 t.2) a
  rw [Encoding.row,b,c,show (code p).left=Stop.exterior by rfl,
    show (code p).right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ _ h,ether]
    apply Queue.Flare.same
    unfold start at *
    omega
  dsimp only
  split
  · simp only [patch,a,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start p y+↑(i-start p y).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]


theorem splitFields (x' y' : Nat) (i : Int) :
    (i<0 → (code p).row (Growth.input x y) i=(code p).row (Growth.input x' y) i) ∧
      (0≤i → (code p).row (Growth.input x y) i=(code p).row (Growth.input x y') i) := by
  rw [encoded,encoded,encoded]
  exact ⟨fun h => by simp [board,h],fun h => by simp [board,Int.not_lt.mpr h]⟩

theorem launched : (simulation p).Rel (test p 0 x y) ((code p).row (Growth.input x y)) := by
  rw [encoded];exact starts _ _ _

theorem correct : Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
    detector.eventually ((code p).row (Growth.input x y)) :=
  (simulation p).correct (launched p x y)

theorem behavior : detector.eventually ((code p).row (Growth.input x y)) ↔
    x≠p ∨ haltAt (phase y)=true := by
  rw [encoded,verdict,flags]

theorem sourceHalts : Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
    x≠p ∨ haltAt (phase y)=true :=
  (correct p x y).trans (behavior p x y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
