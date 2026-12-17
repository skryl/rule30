import Rule30.TrackRideDock

/-! A literal source letter in the last selected position. Its
two possible highs are two sites apart. Before the western
transition they move on the same unedited orbit as the other
letters of the halving array. -/
namespace Rule30.TrackRide
open TrackBrake (clock phase digit view Holds)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def pivot (d : Nat) := clock (2*d+5)
def prepare (d : Nat) := 460+168*d
def initial (b : Bool) := if b then 1 else 4
def pulse (b r : Bool) :=
  if b then if r then 0x1a4f4b967b else 0x6ef4b967b
  else if r then 0x93d2e59ec else 0x1bbd2e59ec

def lane (d : Nat) (b : Bool) (i : Int) :=
  if i<0 then TrackBrake.prior stock (prepare d) (-1-i).toNat
  else digit (initial b) i

def Line (x : Row) (d : Nat) (b : Bool) :=
  ∀i : Int,i<37 → x (↑(pivot d)+i)=lane d b i

def tap (x : Row) (d t : Nat) (i : Int) := run x t (↑(pivot d)+i-↑t)

theorem duration (d : Nat) : pivot d=prepare d+11 := by
  unfold pivot clock prepare;omega

theorem repetition (b : Bool) (k : Nat) :
    Holds (view (digit (initial b)) (clock k)) 37 (pulse b (phase k)) := by
  induction k with
  | zero =>
    have l : Holds (digit (initial b)) 37 (initial b) := fun _ _ => rfl
    rw [←show TrackBrake.iterate (initial b) 51 % 2^37=pulse b (phase 0) by
      cases b <;> decide +kernel]
    exact l.after 51
  | succ k ih =>
    have a : ∀r : Bool,TrackBrake.iterate (pulse b r) 84 % 2^37=pulse b (!r) := by
      cases b <;> decide +kernel
    rw [show clock (k+1)=clock k+84 by unfold clock;omega,TrackBrake.again,TrackBrake.parity,←a]
    exact ih.after 84

theorem lane_east (d : Nat) (b : Bool) (i : Int) (u : -2*↑(prepare d)≤i) :
    lane d b i=digit (initial b) i := by
  rw [lane]
  split
  · rw [TrackBrake.prior_blank _ _ _ (by omega),digit,if_neg (by omega)]
  rfl

theorem lane_west (d : Nat) (b : Bool) :
    TrackBrake.west (view (lane d b) (prepare d))=stock := by
  apply TrackBrake.prior_exact
  funext n
  rw [TrackBrake.west,lane,if_pos (by omega),show (-1-(-1-↑n:Int)).toNat=n by omega]

variable {x : Row} {d k t : Nat} {b : Bool}

theorem Line.transfer (h : Line x d b) (t : Nat) (i : Int) (g : i<37) :
    tap x d t i=view (lane d b) t i :=
  TrackBrake.cone (a:=↑(pivot d)) (j:=i) (fun r _ e => h r (by omega))

theorem Line.clear (h : Line x d b) (t : Nat) (i : Int)
    (r : -2*↑(prepare d)+2*↑t≤i) (g : i<37) :
    tap x d t i=view (digit (initial b)) t i := by
  have p := TrackBrake.cone (x:=lane d b) (y:=digit (initial b)) (a:=0) (j:=i) (t:=t)
    (by intro j l u;rw [Int.zero_add,lane_east _ _ _ (by omega)])
  rw [Int.zero_add] at p
  rw [h.transfer _ _ g,p]

theorem Line.phase (h : Line x d b) (k : Nat) (i : Int)
    (r : -2*↑(prepare d)+2*↑(clock k)≤i) (g : i<37) :
    tap x d (clock k) i=digit (pulse b (TrackBrake.phase k)) i := by
  rw [h.clear _ _ r g,repetition b k i (by omega)]

theorem Line.bit (h : Line x d b) (l : k≤2*d+4) (i : Nat) (g : i<37) :
    tap x d (clock k) i=(pulse b (TrackBrake.phase k)).testBit i := by
  rw [h.phase _ _ (by unfold prepare clock;omega) (by omega),digit,if_pos (by omega)]
  rfl

theorem Line.west (h : Line x d b) : front (run x (prepare d)) 0=stock := by
  funext n
  have p := congrFun (lane_west d b) n
  rw [TrackBrake.west,←h.transfer _ _ (by omega),tap,duration,
    show ↑(prepare d+11:Nat)+(-1-↑n)-↑(prepare d)=10-↑(0:Nat)-↑n by omega] at p
  exact p

end Rule30.TrackRide
