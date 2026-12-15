import Rule30.CompassGrowthCounterRaceSim

/-!
A binary pair supplies disjoint left and right inputs. Independent
fields meet at the fixed origin. The exterior phase is constant over
all input lengths. Neither field depends on the comparison outcome.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Stop (detector)

def start (x : Nat) : Int := 6-143*(64*↑x+13)
@[irreducible] def patch (x y : Nat) := List.ofFn fun i : Fin (head y+3-start x).toNat =>
  seed x y (start x+↑i.val)

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start u := start (Growth.operands u).1
  data u := patch (Growth.operands u).1 (Growth.operands u).2

variable (x y : Nat)

theorem outside (i : Int) (h : i<start x) : seed x y i=ether i := by
  have a := high.live.1
  rw [←(under x).1] at a
  have w := Queue.Flare.Back.past a
  rw [seed,if_pos (by unfold start at h;omega),
    w i (by unfold Queue.Flare.gate change;unfold start at h;omega),ether]
  apply Queue.Flare.same
  unfold Queue.Flare.gate change
  omega

theorem blank (i : Int) (h : head y+3≤i) : seed x y i=false := by
  rw [seed,if_neg (by unfold head at h;omega),upper,if_neg (by omega),decide_eq_false (by omega)]

theorem encoded : code.row (Growth.input x y)=seed x y := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  have b : code.start (Growth.input x y)=start x := congrArg (fun p : Nat × Nat => start p.1) a
  have c : code.data (Growth.input x y)=patch x y := congrArg (fun p : Nat × Nat => patch p.1 p.2) a
  rw [Encoding.row,b,c,show code.left=Stop.exterior by rfl,
    show code.right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ h,ether]
    apply Queue.Flare.same
    unfold start at *
    omega
  dsimp only
  split
  · simp only [patch,a,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start x+↑(i-start x).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem separate (x' y' : Nat) (i : Int) :
    (i<0 → code.row (Growth.input x y) i=code.row (Growth.input x y') i) ∧
      (0≤i → code.row (Growth.input x y) i=code.row (Growth.input x' y) i) := by
  rw [encoded,encoded,encoded]
  exact ⟨fun h => by simp [seed,h],fun h => by simp [seed,Int.not_lt.mpr h]⟩

theorem launch : simulation.Rel (initial x y) (code.row (Growth.input x y)) := by
  rw [encoded]
  exact starts _ _

theorem realizes : Halts (Two.step program) (Two.stopped program) (initial x y) ↔
    detector.eventually (code.row (Growth.input x y)) := simulation.correct (launch _ _)

theorem behavior : detector.eventually (code.row (Growth.input x y)) ↔ y≤x := by
  rw [encoded,verdict]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
