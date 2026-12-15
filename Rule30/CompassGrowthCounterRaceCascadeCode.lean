import Rule30.CompassGrowthCounterRaceCascadeBoard

/-!
Any spaced list depending only on Y gives a finite patch with
the same two exterior periods. The bound uses the full schedule,
regardless of any earlier reports.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
open Stop (detector)

def length (p : Nat) (ns : List Nat) := meet p+span p (meet p) ns
def start (p : Nat) (ns : List Nat) : Int := 6-143*(1+32*↑(length p ns)/143)

@[irreducible] def patch (p x : Nat) (ns : List Nat) :=
  List.ofFn fun i : Fin (head (x+1)+3-start p ns).toNat =>
    board p x ns (start p ns+↑i.val)

def code (p : Nat) (plan : Nat → List Nat) : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start u := start p (plan (Growth.operands u).2)
  data u := patch p (Growth.operands u).1 (plan (Growth.operands u).2)

variable (p x : Nat) (ns : List Nat)

theorem outside (g : Spaced p (meet p) ns) (i : Int) (h : i<start p ns) : board p x ns i=ether i := by
  have f := exterior g
  have a : Queue.Flare.Base (run (field p ns) (meet p)) (6-32*↑(span p (meet p) ns))
      (18+39*↑(meet p)-32*↑(span p (meet p) ns)) := by
    intro j l
    rw [fit _ _ g (by omega)]
    exact f j l
  have w := Queue.Flare.Back.past a
  unfold start length at h
  rw [board,if_pos (by omega),w _ (by omega),ether]
  apply Queue.Flare.same
  omega

theorem blank (i : Int) (h : head (x+1)+3≤i) : board p x ns i=false := by
  rw [board,if_neg (by unfold head at h;omega),upper,if_neg (by omega),decide_eq_false (by omega)]

variable (plan : Nat → List Nat) (y : Nat)

theorem encoded (g : Spaced p (meet p) (plan y)) :
    (code p plan).row (Growth.input x y)=board p x (plan y) := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  have b : (code p plan).start (Growth.input x y)=start p (plan y) :=
    by simp only [code,a]
  have c : (code p plan).data (Growth.input x y)=patch p x (plan y) :=
    by simp only [code,a]
  rw [Encoding.row,b,c,show (code p plan).left=Stop.exterior by rfl,
    show (code p plan).right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ g _ h,ether]
    apply Queue.Flare.same
    unfold start at *
    omega
  dsimp only
  split
  · simp only [patch,a,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start p (plan y)+↑(i-start p (plan y)).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank p x (plan y) i (by omega)]
  simp [Watched.code,Period.read]

theorem splitFields (g : ∀ u,Spaced p (meet p) (plan u)) (x' y' : Nat) (i : Int) :
    (i<0 → (code p plan).row (Growth.input x y) i=(code p plan).row (Growth.input x' y) i) ∧
      (0≤i → (code p plan).row (Growth.input x y) i=(code p plan).row (Growth.input x y') i) := by
  rw [encoded _ _ _ _ (g y),encoded _ _ _ _ (g y),encoded _ _ _ _ (g y')]
  exact ⟨fun h => by simp [board,h],fun h => by simp [board,Int.not_lt.mpr h]⟩

theorem behavior (g : Spaced p (meet p) (plan y)) :
    detector.eventually ((code p plan).row (Growth.input x y)) ↔
      x≠p ∨ ∃ n∈plan y,send (phase n)=true := by
  rw [encoded _ _ _ _ g,verdict _ _ _ g]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
