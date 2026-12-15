import Rule30.CompassGrowthCounterRaceInterlockCarry

/-!
Use the same lower installation for the two legitimate register
values 13q+12 and 13q+13. The former selects the eleven-cell
alternative. All other values use the ordinary Store layout.
The alternative is prepared using only P and Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock

def carry (y : Nat) := (y+1)%13=0
instance (y : Nat) : Decidable (carry y) := by unfold carry;infer_instance

def baseY (y : Nat) := if carry y then y+1 else y

def short (p x y : Nat) : Row := fun j =>
  if j<0 then armed (board p p (plan (y+1))) p 2 y j
  else board p x (plan (y+1)) j

def row (p x y : Nat) := if carry y then short p x y else board p x (plan y)

variable {p x y : Nat} {j : Int}

theorem short_eq (p y : Nat) :
    short p p y=armed (board p p (plan (y+1))) p 2 y := by
  funext j
  rw [short]
  split
  · rfl
  exact (outside _ _ _ (by omega)).symm

theorem short_far (p x y : Nat) (h : j< -19-↑(time p (2+y)) ∨ -9-↑(time p (2+y))<j) :
    short p x y j=board p x (plan (y+1)) j := by
  rw [short]
  split
  · rename_i u
    rw [armed,outside _ _ _ h,board,board,if_pos u,if_pos u]
  rfl

theorem left (p x y : Nat) (j : Int) (l : j<0) : row p x y j=row p p y j := by
  by_cases h : carry y <;> simp [row,short,board,l,h]

theorem right (p x y : Nat) (j : Int) (l : 0≤j) : row p x y j=upper (x+1) j := by
  by_cases h : carry y <;> simp [row,short,board,Int.not_lt.mpr l,h]

theorem split (p x y x' y' : Nat) (j : Int) :
    (j<0 → row p x y j=row p x' y j) ∧
    (0≤j → row p x y j=row p x y' j) :=
  ⟨fun h => (left p x y j h).trans (left p x' y j h).symm,
    fun h => (right p x y j h).trans (right p x y' j h).symm⟩

theorem pair_far (p x : Nat) (h : carry y) (b : j< -19-↑(time p (2+y)) ∨ -9-↑(time p (2+y))<j) :
    row p x y j=row p x (y+1) j := by
  have n : ¬carry (y+1) := by unfold carry at *;omega
  rw [row,if_pos h,row,if_neg n,short_far _ _ _ b]

theorem pair_rightmost (p x : Nat) (h : carry y) :
    Rightmost (row p x y) (row p x (y+1)) (-9-↑(time p (2+y))) := by
  refine ⟨?_,fun j l => pair_far p x h (Or.inr l)⟩
  have n : ¬carry (y+1) := by unfold carry at *;omega
  rw [left p x y _ (by omega),left p x (y+1) _ (by omega),row,if_pos h,row,if_neg n,short_eq]
  exact (difference _ _).1

def begin (p y : Nat) := Cascade.start p (plan (baseY y))

theorem low (p x y : Nat) (j : Int) (l : j<begin p y) : row p x y j=ether j := by
  unfold begin baseY at l
  rw [row]
  by_cases h : carry y
  · rw [if_pos h] at l
    rw [if_pos h,short_far]
    · exact Cascade.outside _ _ _ (Store.planned _ _) _ l
    left
    unfold Cascade.start Cascade.length plan at l
    rw [Store.unfold_probes,span] at l
    unfold gap finish visit meet at l
    unfold time visit;omega
  rw [if_neg h] at l
  rw [if_neg h]
  exact Cascade.outside _ _ _ (Store.planned _ _) _ l

@[irreducible] def data (p x y : Nat) :=
  List.ofFn fun i : Fin (head (x+1)+3-begin p y).toNat =>
    row p x y (begin p y+↑i.val)

def encoding (p : Nat) : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start u := begin p (Growth.operands u).2
  data u := data p (Growth.operands u).1 (Growth.operands u).2

theorem encoded (p x y : Nat) :
    (encoding p).row (Growth.input x y)=row p x y := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  have b : (encoding p).start (Growth.input x y)=begin p y := by simp only [encoding,a]
  have c : (encoding p).data (Growth.input x y)=data p x y := by simp only [encoding,a]
  rw [Encoding.row,b,c,show (encoding p).left=Stop.exterior by rfl,
    show (encoding p).right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,low p x y _ h,ether]
    apply Queue.Flare.same
    unfold begin Cascade.start at *
    omega
  dsimp only
  split
  · simp only [data,a,List.get_eq_getElem,List.getElem_ofFn]
    rw [show begin p y+↑(i-begin p y).toNat=i by omega]
  rename_i h
  simp only [data,List.length_ofFn] at h
  rw [right _ _ _ _ (by unfold head at h;omega),upper,if_neg (by omega),decide_eq_false (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
