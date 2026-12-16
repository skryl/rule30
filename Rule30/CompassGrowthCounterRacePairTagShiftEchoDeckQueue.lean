import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckMap

/-!
At the common row one tick after the last U report all V
letters are still present in the ordinary queue. Their variable
bits occupy explicit queue offsets, with a one-place correction
for the marked branch. None of the V reports has arrived yet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck

def meet (m c : Nat) := delay c+22*m+13
def phase (m c : Nat) := 2*c+(2*m+1)
def position (m c : Nat) (b : Bool) (j : Nat) := 12*(c-m-1+j)+4+b.toNat
def distance (m c j : Nat) := delay c+22*(m-j)+12

variable {n m c j i k : Nat} {b : Bool} {v : Stream}

theorem dates (a : room n m c) (l : j≤m) :
    11*Cut.crossing c 1 j+12<meet m c ∧ meet m c<11*Cut.target c j+12 ∧
    meet m c=22*j+1+distance m c j ∧
    delay c<distance m c j ∧ distance m c j≤delay c*2 := by
  unfold room at a
  unfold meet distance delay Cut.target Cut.crossing;omega

theorem layout (_a : room n m c) (l : j≤m) :
    site n m (meet m c) j=station n m c 1+22*↑(m-j:Nat)+12 ∧
    site n m (meet m c) j=Payload.port n m+↑(distance m c j) := by
  unfold site meet station distance
  omega

theorem letter_width (c m : Nat) (v : Stream) (i : Nat) :
    (letter c m v i).length=6 := by
  unfold letter
  repeat' split
  all_goals rfl

theorem indexed (c m : Nat) (v : Stream) (i : Nat) (l : j<k) :
    (series c m v i k)[6*j+4]?=(letter c m v (i+j))[4]? := by
  induction j generalizing k i with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [series,List.getElem?_append_left (by rw [letter_width];omega),Nat.add_zero];rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [series,List.getElem?_append_right (by rw [letter_width];omega),
        letter_width,show 6*(j+1)+4-6=6*j+4 by omega,ih _ (by omega),
        show i+1+j=i+(j+1) by omega]

theorem live (a : room n m c) (b : Bool) (v : Stream) (l : j≤m) :
    (state c m b v (phase m c)).tape[position m c b j]?=some (v j) := by
  have p : 2*m+1≤limit c m := by unfold limit;unfold room at a;omega
  have f : remaining c m b (2*m+1)=2*c-1 := by unfold remaining;split <;> omega
  have h := a
  unfold room at h
  have q := indexed (j:=2*(c-m-1+j)) (k:=2*c-1) c m v (2*m+1) (by omega)
  rw [letter,if_neg (by omega),if_pos (by omega),
    show (2*m+1+2*(c-m-1+j)-(2*c-1))/2=j by omega,
    show 6*(2*(c-m-1+j))+4=12*(c-m-1+j)+4 by omega] at q
  rw [phase,intake a v (.inr p),f,position]
  cases b <;> exact q

theorem reaches_head (a : room n m c) (b : Bool) (v : Stream) (l : j≤m) :
    (source (input c m b v) (6*phase m c+position m c b j)).tape.head?=some (v j) := by
  have f := returned a b v l
  rw [show 6*phase m c+position m c b j=6*(2*c+(2*c-1+2*j))+(4+b.toNat)
    by unfold phase position;unfold room at a;omega]
  exact f

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
