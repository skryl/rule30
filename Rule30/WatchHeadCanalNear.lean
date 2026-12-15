import Rule30.WatchHeadCanalOscillatorResult
import Rule30.DoubleRelayWatchBeatLate

/-! Move the entire oscillator sender by an integral number of
western periods. The tag orbit stays unchanged up to translation.
The stationary observer stays at site 2. The two-counter proof gives
the closest compatible opening for this fixed release tick. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Center (word_bit)
open Center.Reverse (word short)

def saved (T : Nat) := 143*((2*T+2)/3)
def slide (T : Nat) (x : Row) : Row := fun i => x (i+↑(saved T))
def due (T : Nat) := Window.date T+1

theorem moves (T : Nat) (x : Row) (t : Nat) :
    run (slide T x) t=slide T (run x t) := by
  funext i
  change run (slide T x) t i=run x t (i+↑(saved T))
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

variable {T t : Nat} {x : Row}

theorem nearer (T : Nat) :
    Key.address (Window.index T)+↑(saved T)=Key.address (Cable.Oscillator.count T) := by
  unfold Key.address Flare.gate saved Window.index Cable.Oscillator.count;omega

theorem sensor (T : Nat) :
    Window.pin T+↑(saved T)=Cable.Oscillator.pin T := by
  have := nearer T
  unfold Window.pin Cable.Oscillator.pin Key.tap;omega

theorem faster (T : Nat) :
    due T+2*saved T=Cable.Oscillator.delay T ∧ 3*due T≤55*T+942 := by
  unfold due Window.date Window.lag Window.index saved Cable.Oscillator.delay
  omega

theorem gateShift (a : Key.Open (run x t) (Cable.Oscillator.count T) true) :
    Key.Open (run (slide T x) t) (Window.index T) true := by
  rw [moves]
  have s := nearer T
  constructor
  · intro i l
    rw [slide,a.1 _ (by omega),show i+↑(saved T)-Key.address (Cable.Oscillator.count T)=
      i-Key.address (Window.index T) by omega]
  rw [←a.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<17
  · rw [word_bit _ _ l,word_bit _ _ l,slide]
    rw [show Key.address (Window.index T)+↑j+↑(saved T)=Key.address (Cable.Oscillator.count T)+↑j by omega]
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) m),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) m)]

theorem shifted (a : calibrated x T) :
    Window.Report (slide T x) (run x T (Cable.Oscillator.pin T)) (Window.date T) ∧
    Window.Rhythm (slide T x) (run x T (Cable.Oscillator.pin T)) 0 (due T) := by
  have f := gateShift a
  have q := Window.result f
  have r := Window.beat f
  have k : run (slide T x) T (Window.pin T)=run x T (Cable.Oscillator.pin T) := by
    rw [moves,slide,sensor]
  rw [k] at q r
  exact ⟨q,r⟩

theorem decode (a : calibrated x T) (e : 14≤T)
    (h : breaks (slide T x) t) :
    Window.recover t+14=T := by
  have q := Window.inverse (T-14)
  rw [Nat.sub_add_cancel e] at q
  rw [((shifted a).2.first _).mp h |>.2,due,q]
  omega

end Rule30.SparseTag.Tide.Near
