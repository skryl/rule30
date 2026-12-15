import Rule30.WatchHeadCanalDualStable

/-! The installer chooses its entire layout from the input
length. Its only uses of the two data bits are to age a single
raw header to the actual Queue entry and copy the moving upper
row. No input-dependent detector or calibration is used. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)
open Center.Reverse (word)
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 4500

def T (n : Nat) := epoch n+16
def post (n : Nat) := Guard.post (T n)
def startRay (n : Nat) := post n-↑(epoch n)
def delta (n : Nat) := ray n-startRay n
def summit (n : Nat) := (ref n).d-delta n
def date (n : Nat) (a : Bool) := 2*age n a
def spot (n : Nat) (a : Bool) := startRay n+↑(date n a)
def color (n : Nat) := Guard.select (word ((ref n).row (rank n)) (ray n) 9)
def pad (n : Nat) := Guard.pad (T n) (color n)
def feed (n : Nat) (a b : Bool) : Row :=
  fun i => (ref n).row (entry n a b) (i+delta n)
def joinAt (n : Nat) (a b : Bool) : Row :=
  fun i => if i<post n then pad n i else run (feed n a b) (epoch n) i
def start (n : Nat) (a b : Bool) :=
  repair (feed n a b) (epoch n) (post n-1) (joinAt n a b)

variable (n : Nat) (a b : Bool)

theorem late : date n false=epoch n := rfl
theorem early : date n true+4=epoch n := by rw [date,epoch,←separation];omega
theorem latePlace : spot n false=post n := by rw [spot,late,startRay];omega
theorem earlyPlace : spot n true+4=post n := by have := early n;unfold spot startRay;omega

theorem bounds : Flare.site 0≤startRay n ∧ startRay n≤summit n := by
  constructor
  · unfold Flare.site startRay post Guard.post
    rw [Oscillator.coordinate]
    unfold T;omega
  unfold summit delta ray Clock.tap;omega

theorem installed :
    run (start n a b) (epoch n)=joinAt n a b ∧
    ∀t≤epoch n,∀i>post n-1-↑(epoch n)+↑t,run (start n a b) t i=run (feed n a b) t i := by
  apply restore
  intro i hi
  exact if_neg (by omega)

theorem sameWest (i : Int) (l : i<post n) :
    run (start n a b) (epoch n) i=pad n i := by
  rw [(installed n a b).1]
  exact if_pos l

theorem upper (i : Int) (h : startRay n≤i) :
    start n a b i=(ref n).row (entry n a b) (i+delta n) :=
  (installed n a b).2 0 (by omega) i (by unfold startRay at h;omega)

theorem translated (u : Nat) (i : Int) :
    run (feed n a b) u i=run ((ref n).row (entry n a b)) u (i+delta n) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : startRay n≤i) :
    frame (start n a b) u i=frame ((ref n).row (entry n a b)) u (i+delta n) := by
  have z : ∀k≥startRay n,start n a b k=feed n a b k := upper n a b
  rw [Ruler.same z _ _ h,frame,frame,translated]
  congr 1;omega

theorem sample (u : Nat) (j : Int) (h : 0≤j) :
    run (start n a b) (2*u) (startRay n+↑(2*u:Nat)+j)=
      (ref n).row (entry n a b+u) (ray n+j) := by
  rw [show startRay n+↑(2*u:Nat)+j=startRay n+j+↑(2*u:Nat) by omega]
  change frame (start n a b) (2*u) (startRay n+j)=_
  rw [trace _ _ _ _ _ (by omega),Clock.add,period,
    show startRay n+j+delta n=ray n+j by unfold delta;omega]

theorem profile : word (run (start n a true) (date n a)) (spot n a) 9=
    word ((ref n).row (rank n)) (ray n) 9 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<9
  · rw [Center.word_bit _ _ h,Center.word_bit _ _ h,spot,date,sample _ _ _ _ _ (by omega),landing]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) l)]

theorem opened (v : Valid n a b) : run (start n a b) (epoch n) (post n)=b := by
  have q := sample n a b (age n false) 0 (by omega)
  rw [Int.add_zero,Int.add_zero,←show date n false=2*age n false from rfl,
    ←spot,latePlace,late,value _ _ _ v] at q
  exact q

theorem launched : run (start n a true) (date n a) (spot n a)=true := by
  have q := sample n a true (age n a) 0 (by omega)
  rw [Int.add_zero,Int.add_zero,landing,contact] at q
  exact q

theorem gated (v : Valid n a b) : Guard.Pass (T n) (start n a b) (T n) b := by
  have q := Guard.released (T:=T n) (b:=color n) (x:=run (start n a b) (epoch n))
    (sameWest n a b)
  rw [←show post n=Guard.post (T n) from rfl,opened _ _ _ v] at q
  unfold Guard.Pass at *
  rw [←run_add] at q
  exact q

theorem calibrated : Oscillator.calibrated (start n a b) (T n) := by
  have q := Guard.released (T:=T n) (b:=color n) (x:=run (start n a b) (epoch n))
    (sameWest n a b)
  unfold Guard.Pass at q
  rw [←run_add] at q
  exact q.1

end Rule30.Cable.Dual
