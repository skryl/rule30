import Rule30.WatchHeadCanalLatchReceive

/-! Prepare the whole western half of the row once at the
earlier date. For either date the upper trajectory is exactly
the unaltered raw clock from its own initial launch. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)
open Center.Reverse (word)
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 4500

def post (n : Nat) := point (T n)
def startRay (n : Nat) := post n-↑(epoch n)
def delta (n : Nat) := (ref n).tap 10-startRay n
def summit (n : Nat) := (ref n).d-delta n
def spot (n : Nat) (a : Bool) := startRay n+↑(date n a)
def feed (n : Nat) (a b : Bool) : Row :=
  fun i => (ref n).row (entry a b) (i+delta n)
def joinAt (n : Nat) (a b : Bool) : Row :=
  fun i => if i<post n then pad (T n) i else run (feed n a b) (epoch n) i
def start (n : Nat) (a b : Bool) :=
  repair (feed n a b) (epoch n) (post n-1) (joinAt n a b)

variable (n : Nat) (a b : Bool)


theorem earlyPlace : spot n true=post n := by rw [spot,early,startRay];omega
theorem latePlace : spot n false=post n+4 := by rw [spot,late,startRay];omega

theorem bounds : Flare.site 0≤startRay n ∧ startRay n≤summit n := by
  constructor
  · unfold Flare.site startRay post point
    rw [Oscillator.coordinate]
    unfold T;omega
  unfold summit delta Clock.tap;omega

theorem installed :
    run (start n a b) (epoch n)=joinAt n a b ∧
    ∀t≤epoch n,∀i>post n-1-↑(epoch n)+↑t,run (start n a b) t i=run (feed n a b) t i := by
  apply restore
  intro i hi
  exact if_neg (by omega)

theorem sameWest (i : Int) (l : i<post n) :
    run (start n a b) (epoch n) i=pad (T n) i := by
  rw [(installed n a b).1]
  exact if_pos l

theorem upper (i : Int) (h : startRay n≤i) :
    start n a b i=(ref n).row (entry a b) (i+delta n) := by
  have q := (installed n a b).2 0 (by omega) i (by unfold startRay at h;omega)
  rw [run,run,feed] at q
  exact q

theorem translated (u : Nat) (i : Int) :
    run (feed n a b) u i=run ((ref n).row (entry a b)) u (i+delta n) := by
  unfold feed
  generalize (ref n).row (entry a b)=z
  induction u generalizing i with
  | zero => rw [run,run]
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    rw [show i-1+delta n=i+delta n-1 by omega,show i+1+delta n=i+delta n+1 by omega]

theorem sameFrame (u : Nat) (i : Int) (h : startRay n≤i) :
    frame (start n a b) u i=frame ((ref n).row (entry a b)) u (i+delta n) := by
  have z : ∀k≥startRay n,start n a b k=feed n a b k := by unfold feed;exact upper n a b
  rw [Ruler.same z _ _ h,frame,frame,translated]
  rw [show i+↑u+delta n=i+delta n+↑u by omega]

theorem sample (u : Nat) (j : Int) (h : 0≤j) :
    run (start n a b) (2*u) (startRay n+↑(2*u:Nat)+j)=
      (ref n).row (entry a b+u) ((-13:Int)+j) := by
  rw [show startRay n+↑(2*u:Nat)+j=startRay n+j+↑(2*u:Nat) by omega]
  change frame (start n a b) (2*u) (startRay n+j)=_
  rw [sameFrame _ _ _ _ _ (by omega),Clock.add,period,
    show startRay n+j+delta n=(-13:Int)+j by unfold delta;rw [fixedTap];omega]


theorem window : word (run (start n a b) (epoch n)) (post n) 9=profile a b := by
  refine Eq.trans ?_ (phase n a b)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<9
  · rw [Center.word_bit _ _ h,Center.word_bit _ _ h,←earlyPlace,spot,early,epoch,
      sample _ _ _ _ _ (by omega)]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) l)]

theorem pulses :
    run (start n a b) (date n true) (spot n true)=b ∧
    run (start n a b) (date n false) (spot n false)=(a || b) := by
  rw [early,earlyPlace,late,latePlace,run_add]
  exact current (window n a b)

theorem launched : run (start n a true) (date n a) (spot n a)=true := by
  cases a
  · exact (pulses n false true).2
  exact (pulses n true true).1

def stage (e f : Bool) := middle (run (start n a b) (epoch n)) (post n) e f

theorem leg (e f : Bool) :
    Dual.Guard.Pass (T n) (stage n a b e f) 8 (answer a b e f) :=
  pass (t:=T n) (sameWest n a b) (window n a b) e f

theorem gated : Dual.Guard.Pass (T n) (start n a b) (T n) b := by
  have p := leg n a b false false
  rw [show answer a b false false=b by cases a <;> cases b <;> decide] at p
  change Dual.Guard.Pass (T n) (run (run (start n a b) (epoch n)) 4) 8 b at p
  unfold Dual.Guard.Pass at *
  rw [←run_add,←run_add] at p
  exact p

theorem calibrated : Oscillator.calibrated (start n a b) (T n) := (gated n a b).1

end Rule30.Cable.Latch
